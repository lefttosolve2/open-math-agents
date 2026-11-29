import OMAReductions.R_OeisA238902_conjecture_2_R1

/-! # Verified finite range for OeisA238902.conjecture_2.R1.H1

We prove that for every `1 <= n <= 5000`, there exists `0 < k <= (n + 1) / 2` such that
`Nat.primeCounting (Nat.primeCounting (k * n))` is a triangular number.

The proof builds an exact odd-only bitmask Eratosthenes sieve up to `3885221` using binary-doubling
progression marks in `Nat`, proves exact equivalence with `Nat.Prime` on the range, and executes a
dual monotone bit-counting sweep over all `5000` sorted witnesses `(n, k, t)` packed into `50`
words inside `decide +kernel`.
-/

namespace OeisA238902H1

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, k =>
    if k = 0 then 0 else
      let h := k / 2
      let lower := repeatMarks p d h
      let upper := lower <<< (p * h)
      let extra := if k % 2 = 1 then 1 <<< (p * (2 * h)) else 0
      lower ||| (upper ||| extra)

private lemma or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]

private lemma shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i - s) := by
  simp [Bit]

private lemma one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

private lemma repeatMarks_bit (p d k i : ℕ) (hk : k < 2 ^ d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p * j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k / 2) i hd, ih (k / 2) (i - p * (k / 2)) hd]
    constructor
    · rintro (⟨j, hj, eq⟩ | ⟨hle, j, hj, hq⟩ | tail)
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k / 2 + j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k % 2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2 * (k / 2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j < k / 2
      · exact Or.inl ⟨j, hj', rfl⟩
      · right
        by_cases hhigh : j < 2 * (k / 2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j - k / 2, by omega,
            (Nat.mul_sub p j (k / 2)).symm⟩
        · right
          have h0 : k % 2 = 1 := by omega
          have h1 : j = 2 * (k / 2) := by omega
          rw [if_pos h0, one_mark, h1]

def primeMarks0 (p depth width : ℕ) : ℕ :=
  let s := p * p / 2
  if s < width then
    repeatMarks p depth (1 + (width - 1 - s) / p) <<< s
  else 0

def composite0 (ps : List ℕ) (depth width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks0 p depth width ||| mask) 1

private lemma mark0_contains {p d width i j : ℕ} (hp : 0 < p)
    (hw : width < 2 ^ d) (hi : i < width) (hj : i = p * p / 2 + p * j) :
    Bit (primeMarks0 p d width) i := by
  let s := p * p / 2
  have hs : s < width := by dsimp [s]; omega
  have hcount : j < 1 + (width - 1 - s) / p := by
    have hm : j * p ≤ width - 1 - s := by dsimp [s]; rw [Nat.mul_comm]; omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr hm
    omega
  have hdepth : 1 + (width - 1 - s) / p < 2 ^ d := by
    have hd := Nat.div_le_self (width - 1 - s) p
    omega
  unfold primeMarks0
  dsimp only
  rw [if_pos hs, shift_bit]
  refine ⟨by omega, (repeatMarks_bit p d _ _ hdepth).mpr ⟨j, hcount, ?_⟩⟩
  omega

private lemma mark0_sound {p d width i : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hw : width < 2 ^ d) (hm : Bit (primeMarks0 p d width) i) :
    ¬ (2 * i + 1).Prime := by
  unfold primeMarks0 at hm
  dsimp only at hm
  by_cases hs : p * p / 2 < width
  · rw [if_pos hs, shift_bit] at hm
    rcases hm with ⟨hle, hrep⟩
    have hdepth : 1 + (width - 1 - p * p / 2) / p < 2 ^ d := by
      have hd := Nat.div_le_self (width - 1 - p * p / 2) p
      omega
    obtain ⟨j, _, hj⟩ := (repeatMarks_bit p d _ _ hdepth).mp hrep
    have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
    have hmul : 2 * i + 1 = p * (p + 2 * j) := by
      have hi : i = p * p / 2 + p * j := by omega
      have h1 : 2 * (p * p / 2) + 1 = p * p := by omega
      calc 2 * i + 1 = 2 * (p * p / 2) + 1 + 2 * (p * j) := by omega
        _ = p * p + 2 * (p * j) := by rw [h1]
        _ = p * (p + 2 * j) := by ring
    intro hpr
    have hdvd : p ∣ 2 * i + 1 := ⟨p + 2 * j, hmul⟩
    rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | h2
    · omega
    · nlinarith
  · rw [if_neg hs] at hm
    simp [Bit] at hm

private lemma marked0_if_mem {ps : List ℕ} {p depth width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks0 p depth width) i) :
    Bit (composite0 ps depth width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks0 q depth width ||| composite0 ps depth width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private lemma marked0_not_prime {ps : List ℕ} {depth width i : ℕ}
    (hvalid : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1) (hw : width < 2 ^ depth)
    (hm : Bit (composite0 ps depth width) i) : ¬ (2 * i + 1).Prime := by
  induction ps with
  | nil =>
    simp only [composite0, List.foldr_nil, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    subst hm
    decide
  | cons q ps ih =>
    change Bit (primeMarks0 q depth width ||| composite0 ps depth width) i at hm
    rw [or_bit] at hm
    rcases hm with hq | hrest
    · have hqv := hvalid q (List.mem_cons_self ..)
      exact mark0_sound hqv.1 hqv.2 hw hq
    · exact ih (fun p hp => hvalid p (List.mem_cons_of_mem q hp)) hrest

private lemma unit_marked0 (ps : List ℕ) (depth width : ℕ) :
    Bit (composite0 ps depth width) 0 := by
  induction ps with
  | nil => simp [composite0, Bit]
  | cons p ps ih =>
    change Bit (primeMarks0 p depth width ||| composite0 ps depth width) 0
    exact or_bit.mpr (Or.inr ih)

private lemma unmarked_prime0 {ps : List ℕ} {bound depth width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p % 2 = 1 → p ∈ ps)
    (hwidth : width < 2 ^ depth) (hi : i < width)
    (hxbound : 2 * i + 1 < (bound + 1) ^ 2)
    (hx : (composite0 ps depth width).testBit i = false) :
    (2 * i + 1).Prime := by
  let x := 2 * i + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hz : i = 0 := by dsimp [x] at eq; omega
    subst hz
    have hu := unit_marked0 ps depth width
    change (composite0 ps depth width).testBit 0 = true at hu
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have hprime : p.Prime := Nat.minFac_prime hn
  have hsq : p ^ 2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have hsmall : p ≤ bound := by
    by_contra! h
    have hs : (bound + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound + 1) ^ 2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p * q at eq
  have hodd : x % 2 = 1 := by dsimp [x]; omega
  have hop : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨q, eq⟩
    omega
  have hoq : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨p, by rw [eq, Nat.mul_comm]⟩
    omega
  have hp : 0 < p := hprime.pos
  have hord : p ≤ q := by
    rw [eq, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp
  let j := (q - p) / 2
  have hqp : q = p + 2 * j := by dsimp [j]; omega
  have hmul : p * q = p * p + 2 * (p * j) := by rw [hqp]; ring
  have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hop]
  have hline : i = p * p / 2 + p * j := by dsimp [x] at eq; omega
  have hh := marked0_if_mem (complete p hsmall hprime hop) (mark0_contains hp hwidth hi hline)
  change (composite0 ps depth width).testBit i = true at hh
  rw [hx] at hh
  contradiction

def oddPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973
]

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

set_option maxRecDepth 250000 in
private lemma oddPrimes_check :
    ∀ p : Fin 1974, p.val % 2 = 1 → 3 ≤ p.val →
      (∀ d ∈ smallDivs, d * d ≤ p.val → p.val % d ≠ 0) → p.val ∈ oddPrimes := by
  decide +kernel

set_option maxRecDepth 50000 in
private lemma oddPrimes_valid : ∀ p ∈ oddPrimes, 3 ≤ p ∧ p % 2 = 1 := by
  decide +kernel

private lemma oddPrimes_complete : ∀ p ≤ 1973, p.Prime → p % 2 = 1 → p ∈ oddPrimes := by
  intro p hp hpr hodd
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  refine oddPrimes_check ⟨p, by omega⟩ hodd h3 ?_
  intro d hd hdsq hmod
  have hd2 : 2 ≤ d := by
    simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have hlt : d < p := by nlinarith
  rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

def fullComp : ℕ := composite0 oddPrimes 21 1942611

private lemma fullComp_exact {i : ℕ} (hi : i < 1942611) :
    fullComp.testBit i = false ↔ (2 * i + 1).Prime := by
  constructor
  · exact unmarked_prime0 oddPrimes_complete (by decide : 1942611 < 2 ^ 21) hi
      (by omega : 2 * i + 1 < (1973 + 1) ^ 2)
  · intro hpr
    cases hb : fullComp.testBit i
    · rfl
    · exfalso
      exact marked0_not_prime oddPrimes_valid (by decide : 1942611 < 2 ^ 21) hb hpr

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private lemma pop_divide (left right word : ℕ) :
    population (left + right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma pop_crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp hi]

private lemma pop_zero (width : ℕ) : population width 0 = 0 := by
  simp [population]

private lemma pop_pad {d w word : ℕ} (hdw : d ≤ w) :
    population w (word % (1 <<< d)) = population d word := by
  have hw : w = d + (w - d) := by omega
  conv_lhs => rw [hw, pop_divide, pop_crop]
  have hz : (word % (1 <<< d)) >>> d = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
  rw [hz, pop_zero, add_zero]

private def octet (word : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (word % 256))) % 16

set_option maxRecDepth 30000 in
private lemma octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private lemma octet_exact (word : ℕ) : octet word = population 8 word := by
  have ht := octet_table ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hl : octet (word % 256) = octet word := by simp [octet]
  rw [hl] at ht
  exact ht.trans (pop_crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private lemma pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8 + (8 + (8 + 8)) by decide, pop_divide 8 24, pop_divide 8 16, pop_divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

def popVar : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _, 0, _ => 0
  | fuel + 1, d, word =>
    if word = 0 then 0
    else if d ≤ 8 then octet (word % (1 <<< d))
    else if d ≤ 32 then pop32 (word % (1 <<< d))
    else
      let h := d / 2
      popVar fuel h (word % (1 <<< h)) + popVar fuel (d - h) (word >>> h)

private lemma popVar_exact (fuel d word : ℕ) (hd : d ≤ 2 ^ fuel) :
    popVar (fuel + 1) d word = population d word := by
  induction fuel generalizing d word with
  | zero =>
    cases d with
    | zero => simp [popVar, population]
    | succ d' =>
      have h1 : d' + 1 = 1 := by simp at hd; omega
      rw [h1, popVar]
      · by_cases h0 : word = 0
        · rw [if_pos h0, h0, pop_zero]
        · rw [if_neg h0, if_pos (by decide : 1 ≤ 8), octet_exact, pop_pad (by decide : 1 ≤ 8)]
      · omega
  | succ fuel ih =>
    cases d with
    | zero => simp [popVar, population]
    | succ d' =>
      rw [popVar]
      · by_cases h0 : word = 0
        · rw [if_pos h0, h0, pop_zero]
        · rw [if_neg h0]
          by_cases h8 : d' + 1 ≤ 8
          · rw [if_pos h8, octet_exact, pop_pad h8]
          · rw [if_neg h8]
            by_cases h32 : d' + 1 ≤ 32
            · rw [if_pos h32, pop32_exact, pop_pad h32]
            · rw [if_neg h32]
              dsimp only
              have hh1 : (d' + 1) / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hd; omega
              have hh2 : (d' + 1) - (d' + 1) / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hd; omega
              rw [ih ((d' + 1) / 2) _ hh1, ih ((d' + 1) - (d' + 1) / 2) _ hh2, pop_crop]
              have hsum : d' + 1 = (d' + 1) / 2 + ((d' + 1) - (d' + 1) / 2) := by omega
              conv_rhs => rw [hsum, pop_divide]
      · omega

private lemma pop_card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1 : ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

def oddCount (m : ℕ) : ℕ :=
  Nat.count (fun i => (2 * i + 1).Prime) m

private lemma oddCount_step {pos d word : ℕ} (hbound : pos + d ≤ 1942611)
    (hmatch : ∀ j < d, word.testBit j = fullComp.testBit (pos + j)) :
    oddCount (pos + d) = oddCount pos + (d - popVar 22 d word) := by
  have hd21 : d ≤ 2 ^ 21 := by omega
  rw [popVar_exact 21 d word hd21, pop_card_eq]
  unfold oddCount
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range d)
    (fun j => word.testBit j = true)
  rw [Finset.card_range] at hpart
  have hsub : d - ((Finset.range d).filter (fun j => word.testBit j = true)).card =
      ((Finset.range d).filter (fun j => ¬ word.testBit j = true)).card := by omega
  rw [hsub]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hpr⟩
    refine ⟨hj, ?_⟩
    have hb : fullComp.testBit (pos + j) = false := (fullComp_exact (by omega)).mpr hpr
    rw [hmatch j hj, hb]
    decide
  · rintro ⟨hj, hf⟩
    refine ⟨hj, ?_⟩
    have hb : fullComp.testBit (pos + j) = false := by
      rw [← hmatch j hj]
      exact Bool.eq_false_iff.mpr hf
    exact (fullComp_exact (by omega)).mp hb

def oddSlot (x : ℕ) : ℕ := if x < 2 then 0 else (x + 1) / 2

def piFromOdd (x acc : ℕ) : ℕ := if x < 2 then 0 else 1 + acc

private lemma primeCounting_eq (x : ℕ) :
    Nat.primeCounting x = piFromOdd x (oddCount (oddSlot x)) := by
  unfold piFromOdd oddSlot
  by_cases hx : x < 2
  · rw [if_pos hx]
    interval_cases x <;> decide
  · rw [if_neg hx, if_neg hx, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      oddCount, Nat.count_eq_card_filter_range]
    have hset : (Finset.range (x + 1)).filter Nat.Prime =
        insert 2 (((Finset.range ((x + 1) / 2)).filter (fun i => (2 * i + 1).Prime)).image
          (fun i => 2 * i + 1)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hp_lt, hp_pr⟩
        by_cases h2 : p = 2
        · exact Or.inl h2
        · right
          have hodd : p % 2 = 1 := by
            rcases hp_pr.eq_two_or_odd with rfl | h
            · exact absurd rfl h2
            · exact h
          exact ⟨p / 2, ⟨by omega, by rwa [show 2 * (p / 2) + 1 = p by omega]⟩, by omega⟩
      · rintro (rfl | ⟨i, ⟨hi, hpr⟩, rfl⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, hpr⟩
    rw [hset]
    have h2not : 2 ∉ ((Finset.range ((x + 1) / 2)).filter (fun i => (2 * i + 1).Prime)).image
        (fun i => 2 * i + 1) := by
      simp only [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      omega
    rw [Finset.card_insert_of_notMem h2not]
    have hinj : Set.InjOn (fun i => 2 * i + 1)
        ((Finset.range ((x + 1) / 2)).filter (fun i => (2 * i + 1).Prime) : Set ℕ) := by
      intro i _ j _ h
      dsimp only at h
      omega
    rw [Finset.card_image_of_injOn hinj]
    omega

def TargetProp (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
    (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

structure SweepState where
  pos1 : ℕ
  acc1 : ℕ
  word1 : ℕ
  pos2 : ℕ
  acc2 : ℕ
  word2 : ℕ
  seen : ℕ
  deriving DecidableEq

def ValidState (st : SweepState) : Prop :=
  st.pos1 ≤ 1942611 ∧
  st.acc1 = oddCount st.pos1 ∧
  (∀ j < 1942611 - st.pos1, st.word1.testBit j = fullComp.testBit (st.pos1 + j)) ∧
  st.pos2 ≤ 139264 ∧
  st.acc2 = oddCount st.pos2 ∧
  (∀ j < 139264 - st.pos2, st.word2.testBit j = fullComp.testBit (st.pos2 + j)) ∧
  (∀ n : ℕ, st.seen.testBit n = true → TargetProp n)

def stepOne (entry : ℕ) (st : SweepState) : Option SweepState :=
  let t := entry &&& 0xFF
  let k := (entry >>> 8) &&& 0x7FF
  let n := entry >>> 19
  if 0 < k ∧ k ≤ (n + 1) / 2 then
    let x := k * n
    let m1 := oddSlot x
    if st.pos1 ≤ m1 ∧ m1 ≤ 1942611 then
      let d1 := m1 - st.pos1
      let acc1' := st.acc1 + (d1 - popVar 22 d1 st.word1)
      let word1' := st.word1 >>> d1
      let y := piFromOdd x acc1'
      let m2 := oddSlot y
      if st.pos2 ≤ m2 ∧ m2 ≤ 139264 then
        let d2 := m2 - st.pos2
        let acc2' := st.acc2 + (d2 - popVar 22 d2 st.word2)
        let word2' := st.word2 >>> d2
        let z := piFromOdd y acc2'
        if z = Nat.triangular t then
          some ⟨m1, acc1', word1', m2, acc2', word2', st.seen ||| (1 <<< n)⟩
        else none
      else none
    else none
  else none

private lemma stepOne_valid {entry : ℕ} {st st' : SweepState}
    (hv : ValidState st) (hs : stepOne entry st = some st') : ValidState st' := by
  rcases hv with ⟨hp1, ha1, hw1, hp2, ha2, hw2, hseen⟩
  unfold stepOne at hs
  dsimp only at hs
  set t := entry &&& 0xFF
  set k := (entry >>> 8) &&& 0x7FF
  set n := entry >>> 19
  set x := k * n
  set m1 := oddSlot x
  set d1 := m1 - st.pos1
  set acc1' := st.acc1 + (d1 - popVar 22 d1 st.word1)
  set y := piFromOdd x acc1'
  set m2 := oddSlot y
  set d2 := m2 - st.pos2
  set acc2' := st.acc2 + (d2 - popVar 22 d2 st.word2)
  set z := piFromOdd y acc2'
  split_ifs at hs with hk hm1 hm2 htri
  · injection hs with hst
    subst hst
    have hacc1 : acc1' = oddCount m1 := by
      have hpos : st.pos1 + d1 = m1 := by omega
      have hstep := oddCount_step (pos := st.pos1) (d := d1) (word := st.word1)
        (by omega) (fun j hj => hw1 j (by omega))
      rw [hpos, ← ha1] at hstep
      exact hstep.symm
    have hacc2 : acc2' = oddCount m2 := by
      have hpos : st.pos2 + d2 = m2 := by omega
      have hstep := oddCount_step (pos := st.pos2) (d := d2) (word := st.word2)
        (by omega) (fun j hj => hw2 j (by omega))
      rw [hpos, ← ha2] at hstep
      exact hstep.symm
    have hy : Nat.primeCounting x = y := by
      rw [primeCounting_eq x, ← hacc1]
    have hz : Nat.primeCounting y = z := by
      rw [primeCounting_eq y, ← hacc2]
    refine ⟨hm1.2, hacc1, ?_, hm2.2, hacc2, ?_, ?_⟩
    · intro j hj
      dsimp only at hj ⊢
      rw [Nat.testBit_shiftRight, hw1 (d1 + j) (by omega)]
      congr 1; omega
    · intro j hj
      dsimp only at hj ⊢
      rw [Nat.testBit_shiftRight, hw2 (d2 + j) (by omega)]
      congr 1; omega
    · intro m hm
      rw [Nat.testBit_lor, Bool.or_eq_true] at hm
      rcases hm with hold | hnew
      · exact hseen m hold
      · have hmn : m = n := one_mark.mp hnew
        subst hmn
        exact ⟨k, hk.1, hk.2, t, by rw [hy, hz, htri]⟩

def sweepChunk : ℕ → ℕ → SweepState → Option SweepState
  | 0, _, st => some st
  | s + 1, qword, st =>
    match stepOne (qword &&& 0xFFFFFFFF) st with
    | none => none
    | some st' => sweepChunk s (qword >>> 32) st'

private lemma sweepChunk_valid (s qword : ℕ) (st st' : SweepState)
    (hv : ValidState st) (hs : sweepChunk s qword st = some st') : ValidState st' := by
  induction s generalizing qword st with
  | zero =>
    simp only [sweepChunk, Option.some.injEq] at hs
    exact hs ▸ hv
  | succ s ih =>
    unfold sweepChunk at hs
    cases h1 : stepOne (qword &&& 0xFFFFFFFF) st with
    | none => rw [h1] at hs; simp at hs
    | some st1 =>
      rw [h1] at hs
      exact ih (qword >>> 32) st1 (stepOne_valid hv h1) hs

def sweepAll : List ℕ → SweepState → Option SweepState
  | [], st => some st
  | chunk :: rest, st =>
    match sweepChunk 100 chunk st with
    | none => none
    | some st' => sweepAll rest st'

private lemma sweepAll_valid (chunks : List ℕ) (st st' : SweepState)
    (hv : ValidState st) (hs : sweepAll chunks st = some st') : ValidState st' := by
  induction chunks generalizing st with
  | nil =>
    simp only [sweepAll, Option.some.injEq] at hs
    exact hs ▸ hv
  | cons c rest ih =>
    unfold sweepAll at hs
    cases h1 : sweepChunk 100 c st with
    | none => rw [h1] at hs; simp at hs
    | some st1 =>
      rw [h1] at hs
      exact ih st1 (sweepChunk_valid 100 c st st1 hv h1) hs

def initState : SweepState :=
  let comp := fullComp
  ⟨0, 0, comp, 0, 0, comp % (1 <<< 139264), 0⟩

private lemma testBit_mod_shiftLeft (w M j : ℕ) (hj : j < M) :
    (w % (1 <<< M)).testBit j = w.testBit j := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [hj]

private lemma initState_valid : ValidState initState := by
  refine ⟨Nat.zero_le _, by decide, ?_, Nat.zero_le _, by decide, ?_, ?_⟩
  · intro j _
    change fullComp.testBit j = fullComp.testBit (0 + j)
    rw [zero_add]
  · intro j hj
    change (fullComp % (1 <<< 139264)).testBit j = fullComp.testBit (0 + j)
    rw [zero_add]
    exact testBit_mod_shiftLeft fullComp 139264 j (by omega)
  · intro n hn
    change (0 : ℕ).testBit n = true at hn
    simp at hn

def queryChunks : List ℕ := [
  0x2580305070001050100070506f8010506f001050250030506e8010506e0010506d801050248030506d0010506c8010506c0010503600205024003050120060506b8010506b001050358020506a801050238030506a00105035002050698010503f0010401f8020403e8010403e0010401f0020400f8040403d8010403d0010401e8020403c8010403c0010401e002040140030400f0040400a0060403b8010403b0010401d8020403a801040138030403a0010403980104039001040130030403880104038001040378010401280304037001040368010401d0010300e8020301c801030098030301c0010300e0020301b8010301b0010300d802030090030301a8010301a0010300d0020301980103008803030190010300c8020300500503018801030180010300c00203017801030170010300b8020301680103004805030160010300b00203015801030150010300a80203014801030080010200400202007801020028030200700102003802020068010200600102003002020058010200200101001801010010010000080100,
  0x1268010712600107093002070498040702a00707125801070c80010606400206032004060c780106042803060c700106063802060c6801060c600106063002060420030603180406021006060c5801060c500106062802060c480106041803060c40010606200206031004060c3801060c3001060618020604100306020806060c2801060c20010606100206030804060c180106040803060c100106060802060c08010601180b060c000106060002060400030603000406020006060bf801060bf0010605f802060be8010603f803060be0010605f0020602f804060bd801060bd0010605e802060bc801060bc0010605e0020602f004060bb801060bb0010605d802060ba801060ba0010605d0020602e804060b9801060b90010605c802060b8801060b80010605c0020602e004060b7801060780010502800305077801050770010501100705076801050278030507600105075801050750010502700305074801050740010507380105026803050108070507300105072801050720010502600305071801050710010507080105,
  0xe4802081c88010802980b081c8001080e4002080980030804c006081c7801081c7001080e38020805b0050802d80a0802300d081c68010809780308032809081c6001080e3002081c5801081c5001080e2802080970030804b806081c48010805a805081c4001080e2002081c380108096803081c3001080e18020802900b081c2801081c2001080e1002080960030805a0050804b0060802d00a081c1801081c1001080e0802081c08010802280d081c0001080e0002081bf80108059805081bf001080df802081be801081be001080df002081bd8010802880b081bd001080de802080590050802c80a081bc801081bc001080de002081bb801081bb001080dd802081ba80108058805081ba001080dd0020802200d081b9801081b9001080dc802081b8801081b8001080dc002080580050802c00a081b780108092803081b7001080db802081b68010812b001070958020712a8010712a001070950020704a804071298010702a80707129001070948020712880107128001070940020704a00407127801071270010709380207,
  0x3338010a3330010a1998020a1110030a0888060a3328010a3320010a1990020a0cc8040a3318010a1108030a0a38050a3310010a1988020a3308010a3300010a1980020a1100030a0cc0040a0880060a0660080a04400c0a32f8010a32f0010a1978020a0a30050a05180a0a32e8010a10f8030a32e0010a1970020a0cb8040a32d8010a32d0010a1968020a10f0030a0878060a32c8010a0a28050a32c0010a1960020a0cb0040a0658080a32b8010a10e8030a32b0010a1958020a32a8010a260001091300020925f801090ca80309079805090438090925f0010912f8020925e8010925e0010912f002090ca003090650060925d801090568070925d0010912e802090790050925c801090c98030925c0010912e0020925b8010925b0010912d802090c90030906480609043009090218120925a801090788050925a0010912d002090560070902b00e09259801090c8803092590010912c80209258801091cb001080e5802080990030804c80608033009081ca801081ca001080e5002081c9801080988030805b805081c900108,
  0x41b0010b20d8020b41a8010b41a0010b20d0020b15e0030b1068040b0d20050b0af0060b06900a0b05780c0b04600f0b0348140b4198010b3420010a1a10020a1160030a0d08040a08b0060a04580c0a3418010a3410010a1a08020a3408010a1158030a0a68050a3400010a1a00020a0d00040a0680080a0340100a33f8010a33f0010a19f8020a1150030a08a8060a33e8010a33e0010a19f0020a0cf8040a0a60050a05300a0a33d8010a1148030a33d0010a19e8020a33c8010a33c0010a19e0020a1140030a0cf0040a08a0060a0678080a04500c0a33b8010a0a58050a33b0010a19d8020a33a8010a1138030a02b8130a33a0010a19d0020a0ce8040a3398010a3390010a19c8020a1130030a0a50050a0898060a05280a0a3388010a3380010a19c0020a0ce0040a0670080a0338100a3378010a1128030a3370010a19b8020a3368010a0a48050a3360010a19b0020a1120030a0cd8040a0890060a04480c0a3358010a3350010a19a8020a3348010a1118030a3340010a19a0020a0cd0040a0a40050a0668080a05200a0a,
  0x10b8040b0d60050b42d8010b1648030b42d0010b2168020b42c8010b42c0010b2160020b1640030b10b0040b0b20060b0858080b42b8010b0d58050b42b0010b2158020b42a8010b1638030b42a0010b2150020b10a8040b4298010b4290010b2148020b1630030b0d50050b0b18060b04700f0b4288010b4280010b2140020b10a0040b0850080b4278010b1628030b4270010b2138020b4268010b0d48050b4260010b2130020b1620030b1098040b0b10060b4258010b4250010b2128020b4248010b1618030b4240010b2120020b1090040b0d40050b0848080b4238010b4230010b2118020b1610030b0b08060b4228010b4220010b2110020b1088040b4218010b1608030b0d38050b04680f0b4210010b2108020b4208010b4200010b2100020b1600030b1080040b0b00060b0840080b41f8010b41f0010b20f8020b0d30050b41e8010b15f8030b41e0010b20f0020b1078040b41d8010b41d0010b20e8020b15f0030b0af8060b05100d0b41c8010b0d28050b41c0010b20e0020b1070040b0838080b41b8010b15e8030b,
  0x9b8070b4400010b2200020b43f8010b16a8030b0d98050b04880f0b43f0010b21f8020b43e8010b43e0010b21f0020b16a0030b0b50060b43d8010b05380d0b43d0010b21e8020b0d90050b09b0070b04d80e0b43c8010b1698030b43c0010b21e0020b43b8010b43b0010b21d8020b1690030b0b48060b43a8010b0d88050b43a0010b21d0020b4398010b1688030b09a8070b4390010b21c8020b4388010b4380010b21c0020b1680030b10e0040b0d80050b0b40060b0870080b04800f0b4378010b4370010b21b8020b4368010b1678030b4360010b21b0020b10d8040b09a0070b04d00e0b4358010b0d78050b4350010b21a8020b1670030b0b38060b4348010b4340010b21a0020b10d0040b0868080b4338010b1668030b4330010b2198020b0d70050b4328010b0998070b4320010b2190020b1660030b10c8040b0b30060b4318010b4310010b2188020b4308010b1658030b0d68050b04780f0b4300010b2180020b10c0040b0860080b42f8010b42f0010b2178020b1650030b0b28060b42e8010b42e0010b2170020b,
  0x9e8070b4550010b22a8020b4548010b1718030b4540010b22a0020b4538010b4530010b2298020b1710030b07b0090b4528010b4520010b2290020b09e0070b04f00e0b4518010b1708030b4510010b2288020b05500d0b4508010b4500010b2280020b1700030b44f8010b44f0010b2278020b44e8010b16f8030b09d8070b07a8090b44e0010b2270020b44d8010b44d0010b2268020b16f0030b44c8010b44c0010b2260020b44b8010b16e8030b44b0010b2258020b09d0070b04e80e0b44a8010b05480d0b44a0010b2250020b16e0030b0b70060b07a0090b4498010b4490010b2248020b4488010b16d8030b4480010b2240020b4478010b09c8070b4470010b2238020b16d0030b0db0050b0b68060b04900f0b4468010b4460010b2230020b4458010b16c8030b4450010b2228020b4448010b0da8050b4440010b2220020b16c0030b0b60060b09c0070b05400d0b04e00e0b4438010b4430010b2218020b4428010b16b8030b4420010b2210020b0da0050b4418010b4410010b2208020b16b0030b0b58060b4408010b,
  0x6858010d22c8030d0ee8070d04f8150d6850010d3428020d6848010d6840010d22c0030d6838010d14d8050d6830010d6828010d22b8030d6820010d0ee0070d6818010d6810010d14d0050d6808010d6800010d08000d0d67f8010d67f0010d67e8010d14c8050d0ed8070d67e0010d67d8010d67d0010d67c8010d67c0010d14c0050d67b8010d55e0010c2af0020c1578040c55d8010c55d0010c2ae8020c55c8010c55c0010c2ae0020c1570040c0ab8080c55b8010c55b0010c2ad8020c55a8010c55a0010c2ad0020c1568040c5598010c07c80b0c5590010c2ac8020c5588010c0508110c5580010c2ac0020c1560040c0ab0080c0558100c5578010c5570010c2ab8020c5568010c5560010c2ab0020c1558040c5558010c5550010c2aa8020c5548010c5540010c2aa0020c1550040c0aa8080c07c00b0c5538010c5530010c2a98020c5528010c5520010c2a90020c1548040c5518010c5510010c2a88020c5508010c5500010c2a80020c1540040c0aa0080c0500110c54f8010c4560010b22b0020b1720030b4558010b,
  0x6960010d34b0020d2320030d1a58040d1190060d08c80c0d6958010d6950010d34a8020d1510050d0a880a0d6948010d2318030d6940010d34a0020d1a50040d6938010d0f08070d08180d0d6930010d3498020d2310030d1188060d6928010d1508050d6920010d3490020d1a48040d6918010d2308030d6910010d3488020d6908010d6900010d3480020d2300030d1a40040d1500050d1180060d0f00070d0a800a0d08c00c0d68f8010d68f0010d3478020d68e8010d22f8030d68e0010d3470020d1a38040d68d8010d14f8050d68d0010d3468020d22f0030d1178060d08100d0d68c8010d0ef8070d68c0010d3460020d1a30040d0d18080d68b8010d22e8030d68b0010d3458020d14f0050d0a780a0d68a8010d68a0010d3450020d22e0030d1a28040d1170060d08b80c0d6898010d6890010d3448020d0ef0070d6888010d22d8030d14e8050d6880010d3440020d1a20040d0d10080d0688100d6878010d6870010d3438020d22d0030d1168060d6868010d08080d0d6860010d3430020d1a18040d14e0050d0a700a0d,
  0x81e0010e40f0020e2078040e81d8010e2b48030e81d0010e40e8020e81c8010e6a70010d3538020d08300d0d6a68010d2378030d6a60010d3530020d1a98040d6a58010d6a50010d3528020d2370030d11b8060d0f30070d6a48010d6a40010d3520020d1a90040d6a38010d2368030d6a30010d3518020d6a28010d6a20010d3510020d2360030d1a88040d11b0060d08d80c0d6a18010d1538050d0f28070d6a10010d3508020d6a08010d2358030d08280d0d6a00010d3500020d1a80040d69f8010d69f0010d34f8020d2350030d1530050d11a8060d0a980a0d69e8010d69e0010d34f0020d1a78040d0f20070d69d8010d2348030d69d0010d34e8020d69c8010d1528050d69c0010d34e0020d2340030d1a70040d11a0060d08d00c0d69b8010d69b0010d34d8020d69a8010d2338030d0f18070d69a0010d34d0020d1a68040d1520050d0a900a0d08200d0d6998010d6990010d34c8020d2330030d1198060d6988010d6980010d34c0020d1a60040d6978010d2328030d1518050d6970010d34b8020d0f10070d6968010d,
  0xe90090e8308010e12b8070e8300010e4180020e20c0040e1060080e82f8010e2ba8030e82f0010e4178020e82e8010e82e0010e4170020e2ba0030e20b8040e15d0060e0ae80c0e82d8010e82d0010e4168020e0a100d0e82c8010e2b98030e0e88090e82c0010e4160020e20b0040e1058080e82b8010e82b0010e4158020e2b90030e15c8060e82a8010e82a0010e4150020e20a8040e8298010e2b88030e8290010e4148020e8288010e8280010e4140020e2b80030e20a0040e15c0060e1050080e0e80090e0ae00c0e0570180e8278010e8270010e4138020e8268010e2b78030e0a080d0e8260010e4130020e2098040e8258010e8250010e4128020e2b70030e15b8060e8248010e8240010e4120020e2090040e1048080e8238010e2b68030e0e78090e8230010e4118020e8228010e8220010e4110020e2b60030e2088040e15b0060e0ad80c0e8218010e8210010e4108020e8208010e2b58030e8200010e4100020e2080040e1040080e0a000d0e81f8010e81f0010e40f8020e2b50030e15a8060e0e70090e81e8010e,
  0x23c006111ad0081113800b1111e00c1108f018115bb002103d2003102dd804101e900610146009100f480c105ba802103d18031024a805100ac8111007f817105ba002102dd004105b9802103d1003101e8806105b9002102dc8041024a0051012500a103d080310145809105b8802105b8002103d0003102dc004101e8006100f400c10249805105b7802103cf803105b7002102db804109a70010f4d38020f9a68010f9a60010f4d30020f2698040f1ee0050f0f700a0f9a58010f9a50010f4d28020f9a48010f9a40010f4d20020f2690040f1348080f9a38010f1ed8050f9a30010f4d18020f9a28010f83c0010e83b8010e2be8030e83b0010e83a8010e83a0010e2be0030e0ea0090e0a200d0e8398010e8390010e8388010e2bd8030e8380010e8378010e8370010e2bd0030e8368010e8360010e8358010e2bc8030e0e98090e8350010e8348010e8340010e2bc0030e12c0070e8338010e0a180d0e07b8110e8330010e8328010e2bb8030e8320010e4190020e20c8040e8318010e8310010e4188020e2bb0030e15d8060e,
  0x60d00313306806137ed002123f680412548803127ec80212243807127ec00212548003123f6004122a4006121fb008120fd810127eb80212547803127eb002123f5804127ea80212547003122a3806122430071212180e127ea002123f5004121fa80812546803127e9802126bc8021147d8031113980b116bc0021135e004111af008112b1805111ec807116bb8021147d0031123e8061117f009116bb0021135d8041147c803116ba802112b10051115880a116ba0021147c0031135d0041123e006111ec007111ae8081111f00c110f600e1108f818116b98021113900b1147b803112b08051117e809116b90021135c804116b88021147b0031123d806111eb807116b80021135c004112b0005111ae0081115800a110ac0141147a803116b7802116b70021147a0031135b8041123d0061117e0091111e80c112af8051113880b116b6802111eb007110f580e11479803116b60021135b004111ad808116b5802114790031123c806116b50021135a80411478803111ea8071117d809116b4802116b4002114780031135a00411,
  0x6e98031452f00414297808141e280b146e9003143748061452e804142f60071417b00e146e88031424d809146e80031452e00414374006142970081414b810146e7803142f5807140fc8151452d804141e200b140e6817146e7003143738061424d0091452d00414296808146e6803142f50071417a80e146e60031452c80414373006146e58031424c809141e180b1452c004142960081414b010142f480714137811146e50031437280614919802136110031330880613299807139190021348c80413610803133a3805132058091313680f1391880213918002136100031348c00413308006132460081318400c131230101309182013917802133a300513299007131d180a130f50131360f803139170021348b804139168021360f003133078061320500913102812133a2805139160021348b004132458081360e8031329880713915802139150021360e0031348a804133a200513307006131d100a1318380c1313600f139148021360d80313204809139140021348a004132980071324500813122810133a18051391380213,
  0x4c3805152a580915367007151d500d151b380e150ea81a157f0003155f4004153f8006152fa008151fc00c1517d010150fe0181507f030154c30051526180a157ef803155f380415366807157ef003153f7806152a5009154c2805155f3004152f9808157ee803151d480d157ee003155f2804154c2005153f7006153660071526100a151fb80c151b300e15130814151220151509102a15140813157ed803152a4809155f2004152f90081517c810154c1805150f381915365807155f1804154c10051526080a155f1004152f8808151d400d15365007151b280e154c0805155f0804155f0004154c0005152f80081517c0101514001315364807155ef804154bf805151d380d155ef00415364007152f7808151b200e157e9003154bf005153f4806152a30091519500f155ee804157e8803154be80515363807157e8003155ee004153f4006151fa00c156eb8031424e80914530804146eb00314375806142f7007141e300b1417b80e140fd0151407e82a14530004146ea803146ea0031452f804143750061424e009142f680714,
  0x12081e18873804183c1809181fd011180fe822186c280518873004185a2006184d4007182d100c1831280b18872804186c20051836100a181b08141815a019180ad032185a1806183c1009181e08121887200418178017186c18051824080f18871804185a10061831200b182d080c1818901618778004173bc008171de010175f980517192813174fa80617777804175f9005172fc80a17777004174fa006173bb8081727d00c1724c00d1713e818175f8805171fd80f17776804170f681f174f980617776004175f8005173bb008172fc00a171dd81017775804174f90061727c80c17192013175f78051724b80d1713181917775004173ba808178dc803168dc0031646e006163cc007162f4009161e600e1617a01216144015160fc01b1607e0361626a80b168db803168db0031646d806163cb80716190011168da803162f3809168da0031646d0061626a00b16135016163cb007161e580e168d9803167f180315367807155f5004154c4005152fa8081526200a15131014157f1003153f880615141013155f4804157f080315,
  0x13c01e190ed028199418041954a007197678051962b806192d900d19941004194a080819767005193b380a19549807199408041962b0061931580c197668051927780f19940004194a00081925001019100025191f28131962a80619549007192d880d1993f80419766005193b300a191d98141914681d1993f0041962a0061949f8081931500c1918a818197658051993e8041976500519629806193b280a1927700f1913b81e1993e0041949f008192d800d1924f810197648051993d804196290061931480c191f2013190f90261993d004197640051949e808193b200a191d9014190ec8281962880619876804184d60071826b00e1813581c186c50051836280a1829a80d18876004185a4006182d200c186c4805184d5807183c28091831380b1824180f180f7823188758041808e03d185a380618875004186c40051836200a181b1014181788171807d845184d500718874804185a3006183c2009182d180c1829a00d181e1012186c38051831300b1818981618874004184d4807186c3005185a28061836180a1824100f18,
  0x76d005193b680a1994800419630006194a40081936000b1931800c19252010191b00161918c0181912002119090042192db00d1976c8051954d8071927980f199478041913281f1962f806199470041976c005194a3808193b600a191f4013191db014190fa0261907d04c1954d007192a680e1935f80b199468041962f0061931780c1976b8051914781d192da80d19946004194a3008192518101954c8071976b0051962e806193b580a1927900f1913c81e199458041935f00b191af8161976a805199450041962e0061954c007194a28081931700c192a600e1918b818191f381319100825199448041976a005193b500a192da00d191da814190920411962d8061954b80719944004194a200819251010197698051935e80b1927880f1911f821199438041962d0061931680c1913201f197690051954b007193b480a19943004194a1808192d980d1962c8061914701d19768805199428041954a807191f3013190f982619942004197680051962c006194a1008193b400a1931600c1927800f19250810191da0141918b01819,
  0x37e80d1b7920061b5ad8081b50c0091b3c900c1b2860121b2640131b1e48181b1430241b1f98171b26e0111a1370221a5e68071a1f78151a8428051a6e20061a5298081a37100c1a4968091a18781b1a8420051a5e60071a2f300e1a17981c1a6e18061a1cb8171a5290081a2948101a8418051a2c080f1a5e58071a6e10061a4960091a37080c1a24b0121a3c080b1a26d8111a8410051a5288081a11d8251a6e08061a5e50071a2f280e1a1f70151a0fb82a1a8408051a4958091a8400051a6e00061a5280081a3c000b1a37000c1a2c000f1a2940101a1e00161a14a0201a5e48071a83f8051a1018291a6df8061a4950091a26d0111a18701b1a5e40071a5278081a2f200e1a17901c1a83f0051a3bf80b1a6df0061a36f80c1a83e8051a5e38071a4948091a2bf80f1a1f68151a5270081a2938101a6de8061a83e0051a5e30071a3bf00b1a2f180e1a1df8161a26c8111a0908491a6de0061a5268081a4940091a36f00c1a83d8051a5e28071a83d0051a6dd8061a2bf00f1a11d0251a08e84a1a9488041954e007192a700e19,
  0x91f0051b48f80a1b1d30191b38200d1b7998061b5110091b2888121b91e8051b5b30081b91e0051b7990061b48f00a1b3cc80c1b30a00f1b2478141b18501e1b5108091b5b28081b91d8051b38180d1b7988061b2660131b1330261b91d0051b48e80a1b11c8291b7980061b5b20081b5100091b2880121b91c8051b30980f1b1d28191b7978061b38100d1b91c0051b5b18081b48e00a1b2470141b1238281b50f8091b7970061b91b8051b2658131b5b10081b0f802f1b91b0051b7968061b50f0091b48d80a1b30900f1b2878121b18481e1b13b0251b10302d1b38080d1b91a8051b7960061b5b08081b50e8091b91a0051b48d00a1b2468141b1d20191b7958061b5b00081b38000d1b2650131b7950061b50e0091b3ca80c1b2870121b1438241b5af8081b11c0291b19181d1b09f8491b7948061b50d8091b37f80d1b17781f1b7940061b5af0081b3ca00c1b2d78101b1e50181b2648131b7938061b50d0091b2868121b13a8251b5ae8081b37f00d1b7930061b3c980c1b50c8091b5ae0081b2d70101b7928061b19101d1b,
  0x7a08061b49380a1b30d00f1b18681e1b5158091b2688131b38500d1b9268051b7a00061b9260051b49300a1b79f8061b5150091b28a8121b9258051b30c80f1b38480d1b79f0061b9250051b49280a1b5148091b1b181b1b2680131b1340261b79e8061b9248051b19381d1b9240051b79e0061b5b68081b5140091b49200a1b3cf00c1b38400d1b30c00f1b28a0121b2490141b1e78181b18601e1b1450241b1248281b9238051b79d8061b5b60081b5138091b1fc8171b9230051b49180a1b2678131b79d0061b3ce80c1b38380d1b9228051b30b80f1b5b58081b79c8061b5130091b2898121b9220051b49100a1b2488141b79c0061b5b50081b3ce00c1b1e70181b9218051b38300d1b19301d1b5128091b9210051b79b8061b49080a1b30b00f1b2670131b18581e1b1338261b5b48081b9208051b79b0061b5120091b3cd80c1b2890121b1448241b38280d1b9200051b5b40081b49000a1b2480141b1240281b0f882f1b79a8061b91f8051b5118091b30a80f1b10382d1b79a0061b5b38081b3cd00c1b1e68181b2668131b,
  0x1aa0241e13f8301e5fd80a1e57200b1e3860111e1760291e88e8071e49b80d1e3270131e77c8081e6a78091e9108061d7c50071d60b0091d3e280e1d3058121d9100061d6cc0081d57000a1d48800c1d3a000f1d2440181d1d001e1d7c48071d60a8091d20381b1d90f8061d7c40071d6cb8081d3e200e1d1f101c1d56f80a1d4f100b1d90f0061d60a0091d48780c1d3050121d1828241d7c38071d39f80f1d18d8231d6cb0081d90e8061d56f00a1d6098091d4f080b1d7c30071d3e180e1d90e0061d6ca8081d48700c1d7c28071d90d8061d6090091d56e80a1d39f00f1d3048121d20301b1d1cf81e1d48080b1c7130071c38980e1c5808091c1d581b1c6308081c4f380a1c7128071c2e98111c29b0131c1b501d1c5800091c48000b1c2400161c1800211c7120071c4f300a1c38900e1c57f8091c7118071c47f80b1c4f280a1c2e90111c1748221c7110071c57f0091c38880e1c47f00b1c23f8161c4f200a1c7108071c57e8091c1b481d1c2e88111c7100071c38800e1c47e80b1c17f8211c4f180a1c57e0091c9270051b,
  0x4098101f27c01a1f13e0341f09f0681f67580a1f93a0071f18082b1f72d0091f5df00b1f3968121f2ef8161f1f50211f0fa8421f8128081f9398071f67500a1f56180c1f23a01d1f4f780d1f72c8091f8120081f4090101f5de80b1f9390071f2ce8171f67480a1f2950191f14a8321f8118081f72c0091f56100c1f3960121f9388071f4f700d1f27b81a1f5de00b1f2ef0161f9380071f8110081f67400a1f4088101f1d80231f72b8091f56080c1f9378071f5dd80b1f4f680d1f1f48211f8108081f23981d1f72b0091f67380a1f3958121f49d00d1e3ff80f1e29b8171e77f0081e3280131e1940261e8910071e3870111e57380b1e5ff00a1e2ff8141e6a98091e23881b1e77e8081e4ff00c1e27f8181e8908071e49c80d1e6a90091e5fe80a1e57300b1e3ff00f1e3548121e1ff81e1e1ef01f1e8900071e77e0081e3868111e3278131e4fe80c1e88f8071e6a88091e77d8081e5fe00a1e49c00d1e2ff0141e0ec0411e57280b1e3fe80f1e88f0071e77d0081e6a80091e4fe00c1e3be8101e3540121e27f0181e23801b1e,
  0x50980f213fa013218650092156580e21399015211cc82a219718082178e00a213c70142164b80c215cf80d214718112113d03d2186480921971008214b88102178d80a2150900f2128481e218bd808206fe00a202cc019205d380c203ae013201d70262013a039200eb84c2065b00b208bd0082045e810206fd80a204a900f2025481e208bc808205d300c2065a80b206fd00a201e3825203ad813208bc0082056000d2045e010204a880f202cb8192065a00b205d280c206fc80a204fd80e201ff023200ff846208bb8082055f80d2065980b208bb008206fc00a205d200c204a800f2045d8102037e0142025401e203ad013201d6826204fd00e2027e81c208ba808201b4029206fb80a2065900b2055f00d202cb019207c2009205d180c203e1012201f0824204a780f208ba0082045d010204fc80e206fb00a2037d814207c18092065880b203ac8132055e80d208b9808205d100c201fe8232093b0071f49d80e1f8138081f67600a1f5df80b1f93a8071f72d8091f2958191f1d88231f2cf0171f8130081f56200c1f4f800d1f,
  0x64080e235260112329302223149844239b9809238c080a234cb0112264480d226ca00c225178102290d009224868122264400d2232201a224ca811226c980c2256e00f2238a8172290c809225170102228b820222a081f2264380d2290c009226c900c224860122230401b221820362256d80f223e081522253823224ca011225168102290b8092264300d2232181a226c880c2238a0172290b0092256d00f22485812221cf02d224c9811220fb0532264280d226c800c22516010223e0015222a001f2228b0202290a8092230381b2256c80f2290a009226c780c2264200d224850122232101a2224282422190834224c9011222530232278f80a2156680e218668092147281121973008214b98102114803b213fa81321399815215d080d218660092178f00a2164c80c2150a00f213c7814213060192128501e211830322114283c2110204b219728082156600e212b301c21159838214720112123902221865809212cc81b2178e80a219720082164c00c215d000d214b901021326018212e801a2127001f211f00272117403421,
  0x32681e2489780b2474500d247e000c246c000e245e801024540012243f0018241f80302458f011242c78222489700b2474480d2418c83d247df80c246bf80e245e78102489680b2453f8122458e8112420282f247df00c2474400d243ef8182426c0272428d8252489600b246bf00e244f8813245e7010247de80c2458e0112453f012242c70222429f8242474380d2489580b246be80e246be00d239bd009234de812238c380a23281023237f780b2374d80c239bc809235d780f2357a010236bd80d238c300a23461814237f700b233fb816232d381f239bc0092374d00c234de012233a68182326f024238c280a236bd00d235d700f232eb81e2323f0272315904123579810239bb809237f680b232a78212374c80c2364180e238c200a23461014239bb009234dd812231dd02f237f600b233fb016235d680f232808232374c00c23579010233a6018238c180a239ba8092364100e2332081c232d301f237f580b239ba009238c100a2374b80c235d600f234dd01223460814232eb01e2326e8242317583c23578810237f500b23,
  0x2e48232593400b2549a016257c980d2597800a247e400c2465000f245eb010244bc014243f2018241f90302489b80b2474880d242de821245428122497780a2428f025244fb813247e380c24482015245918112489b00b2464f80f2474800d245ea810243a401a2424f029241ee8312497700a244bb814247e300c24542012243f1818242a10242489a80b2430d81f2474780d2497680a2464f00f24591011244fb013242c88222427d826240ff05f245ea010244818152489a00b247e280c242de0212497600a244bb014242b40232474700d245418122464e80f2418d03d2489980b245908112428e825247e200c245e9810243f1018241f88302497580a244810152474680d243c88192489900b2497500a247e180c2464e00f24541012244ba814245e901024590011242c80222474600d246c100e2436081c2489880b2497480a240eb067247e100c243f08182464d80f242b3823245408122497400a2489800b245e8810244ba014243c8019241e40322474580d2458f811246c080e247e080c2428e0252497380a2464d00f24,
  0x537016273d301e2737a02127576815278d300d2765f8122746981a272f10272798f00c274c7818277a580f2728c82d278d280d275bc01427319825275368162798e80c2765f01227576015277a500f273d281e278d200d2746901a27379821271f183b2798e00c2772a810274c7018272638302727082f27257031275bb814270e6079266650112685c80d262c98272673f00f264590192631b0232617304b262f00252640681b266648112685c00d261ac0412673e80f2685b80d26458819266640112673e00f2640601b264f00162631a8232685b00d262c902726655810254680172593680b251e98352573d00e255f60112539e81c252fb022257cb80d2593600b2549b0162540d81925655010257cb00d2573c80e253e581a252e50232518f04125172846255f58112593580b25467817251d78372587100c255a0812257ca80d2573c00e256548102539e01c2593500b2549a8162587080c2540d01925206832257ca00d253e501a2593480b253118212573b80e254670172587000c25654010255a00122532a020252d002425,
  0x29d02c2731b825278d800d2772f8102746c01a2799480c277aa00f27663012275bf814273d501e274ff817271aa845278d780d27539816274990192799400c2772f01027397820277a980f2727202f2760c81327662812275bf014272df8282737b821278d700d2746b81a2799380c272cd8292772e810277a900f273d481e275390162729c82c278d680d274988192799300c276620122760c01327204039275be8142772e01027397020277a880f2799280c278d600d2746b01a27661812275388162737b0212760b8132799200c277a800f275be0142757801527498019273d401e272df02827258031271ea03c2718804b278d580d2727182f272cd0292799180c27661012278d500d2746a81a277a780f275380162729c02c275bd814275778152799100c274c881827497819278d480d2737a821277a700f27660812273d381e2728d02d2799080c27537816278d400d275bd0142746a01a275770152731a025277a680f2799000c27660012274c801827257831274970192727102f278d380d2798f80c277a600f275bc81427,
  0x51e018283d682028595016282ca82c284e9819288c580e286d2812285d9015282ec82a2867681328281831287390112839c822283b88212823b8372813d863287ac810288c500e286238142846281c286d20122851d8182836902428594816285d8815282fe829284e90192827483228738811287ac010283d6020288c480e28623014286d1812288c400e28738011285d8015285940162851d0182846201c283b80212839c022282ec02a282ca02c281dc042281ce0442897080d28325827284e8819286d101228622814283688242897000d284b801a28737811282fe029285938162823b0372851c8182896f80d286d081228622014284e80192831102828274032283b7821287370112839b822287ab80f2757a8152737c8212731c0252718e04a27500817275c08142799600c277308102753a8162727282f278d900d277ab00f2746c81a273d581e2799580c27730010275c00142750001727398020272e00282728002e271cc04027663812278d880d272ce029277aa80f274998192718884b2799500c2753a0162737c02127,
  0x2c50322a47781f2a8a78102a5c50182a2e28302a8be00f297490122945f01e293a4824292ea02d2917505a2963e815297b68112950b01a292858342995d80e2953e819294db01b293f90212938b0252995d00e297b60112963e015294ae81c293db0222931f02a292920332918f854291490662950a81a2995c80e2953e0192929f032297b58112963d815294da81b2995c00e294ae01c297b5011293da822295758182948481d291818572953d8192995b80e2963d0152931e82a294da01b297b4811292918332995b00e294ad81c293be023291df046295750182963c815296e48132953d0192929e832297b40112948401d293da0222924203a291ed044291210742995a80e29625014285960162873a811288c700e285da0152846381c282ed02a2828203128176854287ae010283d7020286d3812286778132851e818288c680e2873a01128624814284ea0192839d02228275032281ce84428595816283b9021281dc842287ad810285d9815286d30122836982428677013288c600e2846301c28739811287ad0102862401428,
  0x9300112c7700152c4e18202c3100332c37882d2c8ad0122c4568242c56281d2c9c28102c92f8112c63f0192c60181a2c53481e2c4010272c31f8322c20084e2c7190162c38c82c2c76f8152c5c881b2c27a83f2c4760232c8ac8122c9c20102c4e10202c92f0112c76f0152c7188162c20704d2c60101a2c3008342c9c18102c8ac0122c7ce0142c5c801b2c53401e2c3e70282c37802d2c2e40362c92e8112c30f8332c2d68372c59301c2c4008272c7cf8132b7cf0132b3e78262b4028252b2b28372b6730172b7ce8132b7b30122a52201b2a3d98242a2910362a1b60512a14886c2a6068172a2d40312a58b0192a2c58322a74b0132a3a58262a8a90102a5c60182a2e30302a38d8272a6ed8142a7b28122a93c80f2a18e8592a6060172a30302e2a2020452a10108a2a52181b2a8a88102a74a8132a58a8192a93c00f2a7b20122a6ed0142a5c58182a49e01e2a3d90242a3768282a31402d2a18a05a2a8a80102a6058172a74a0132a3a50262a93b80f2a4c681d2a7b18122a52101b2a38d0272a2908362a6ec8142a58a0192a,
  0x58201e2d3ac02d2d2c103c2d1d605a2d9b80112d4dc0222d61e81b2d7828162d8b20132d7de0152d3ef02a2d31e0352d2e60392d4078292d92d8122d3d782b2d5018212d9b78112d58181e2d8b18132d7820162d7dd8152d92d0122d61e01b2d30f0362d9b70112d4db8222d3ab82d2d9330112c56481d2c2558432c8b00122c4e30202c4580242c6cc8172c7d18142c71b8162c4bd0212c5ca81b2c60381a2c9328112c7720152c8af8122c7d10142c56401d2c53601e2c3e88282c2b203a2c9320112c71b0162c4e28202c29003d2c7718152c8af0122c60301a2c5ca01b2c4578242c4020272c3018342c20104e2c4bc8212c7d08142c9318112c3108332c71a8162c56381d2c8ae8122c7710152c53581e2c4770232c37902d2c27b03f2c9310112c60281a2c5c981b2c9c40102c7d00142c6400192c4e20202c3e80282c3200322c2550432c8ae0122c71a0162c4570242c7708152c4018272c9308112c9c38102c56301d2c53501e2c60201a2c3010342c63f8192c4768232c8ad8122c5c901b2c28f83d2c7198162c9c30102c,
  0x65e81a2d8478142d58501e2d2c283c2d9bd8112d8b70132d7330172d45b8262d5048212d7868162d8470142d65e01a2d28c0412d8b68132d2e78392d7328172d3028372d62181b2d2448492d58481e2d1770712d7860162d5040212d3c302c2d38582f2d8b60132d8468142d45b0262d65d81a2d7320172d62101b2d7858162d8b58132d8460142d58401e2d2c203c2d5038212d7318172d65d01a2d52b8202d8b50132d45a8262d2e70392d1738722d8458142d7850162d3020372d18106e2d62081b2d58381e2d7310172d39882e2d8b48132d65c81a2d8450142d7848162d5030212d6e40182d62001b2d52b0202d3720302d3d882b2d8b40132d45a0262d8448142d58301e2d2c183c2d1fe0532d7840162d65c01a2d6e38182d8b38132d61f81b2d5028212d2e68392d1ab8632d8440142d52a8202d1db8592d7838162d65b81a2d58281e2d9b90112d8b30132d4dc8222d4598262d6e30182d4080292d3d802b2d3718302d8438142d61f01b2d7830162d5020212d9b88112d52a0202d8b28132d92e0122d8430142d6e28182d,
  0x7ae8182f6d401b2f51f0242f36a0362f56c0222f8610162f71701a2f38b8342f2d60412f3ec02f2f1f605e2f75f8192f9b38132f8038172f5c28202f5440232f2a20462f8608162f9b30132f71681a2f4d98262f75f0192f56b8222f3af8322f8030172f8600162f5c20202f2e10402f9b28132f3eb82f2f71601a2f75e8192f5438232f3598372f8028172f9b20132f56b0222f4d90262f2d58412f85f8162f5c18202f71581a2f8020172f75e0192f3af0322f9b18132f85f0162f5430232f2a18462f56a8222f3eb02f2f1f585e2f9b10132f4d88262f8018172f71501a2f20605b2f75d8192f5c10202f2e08402f85e8162f3590372f1ac86e2f7030192e5a781f2e8588152e7028192e3938312e5a701f2e29d8432e8580152e7020192e47e0272e25604b2e54f0212e8578152e3e482d2e5a681f2e3ba02f2e7018192e8570152e5010232e3930312e1ab0692e54e8212e5a601f2e7010192e8568152e9370132e3e402d2e7338172d8480142d9338122d8b78132d9be0112d4df0222d26f8442d7870162d40a0292d3c382c2d,
  0x4e602e33617025338aa81a335c7027332e384e3380c01c3370a820336700233390301933963018334b1830331cd0773245f831329510173272481e3240b0353276381d32276857328ed8183251a02a32892019326b202032950817328ed0183272401e3239203c3276301d328918193278781b312828513139103931273053319ae0153174281c315a5824314d702a3126b854315fa822316c681e3135503d31878018314f5029319ad815315ce823311ef8693174201c313a1038311d08703129284f31877818316c601e315fa022315a5024313fc0333136303c312fd044312d2848319ad015314d682a313908393174181c315ce023314f48293187701831628021319ac815316c581e3157d825313b1837315a48243148382d319ac0153174101c313a0838317ba8193063b81f309a9014308c80163046402c3067081e3080c8183076e01a304f4027303b70343027a04e3072781b305da82130262851309a8814307ba019303dd032304b6029302e20433063b01f3031d83e3013f09b308c78152f5448232f9b40132f8040172f,
  0x3c6045362d485c361420cf366da0263636d04c366ad0273635684e36323053368fa01d3694c01c367090253673b0243639d8483671d8233580881f3584d01e35753022353a9844357c8020353000533587a01c344d80313466a0253497e019348ca01b3454602d34465036342ee0513487981c34615827346fa822344a70333440583b343578473497d819348c981b34669825344d78313487901c343c403f3454582d343e383d3497d019346c7023346fa0223437d044348c901b34615027344648363487881c34669025344a68333497c8193432984b3440503b348c881b346f9822347e781e3454502d34357047342a285a346148273450b82f3497c019345ed828344be03234668825347e701e346f9022344a6033343f383c3497b81934614027349048193385981b3370b820332ed84d337c601d333e303a339648183380d01c3339403f338ab81a334e682e3351f82c33617825336d4821335c7827339040193385901b339640183370b020334b2030337c581d338ab01a334cb82f3390381933377841331cd87d3396381833,
  0x1b589f37758025377268263795e81d376f7827372528753758b8313765182b3787d8203778c0243767802a375080363728406c377fd8223740e0433795e01d374af03a3727e06d37757825377260263747403d376f70273787d020375200353778b8243765102b37328856377fd022375a88303750783637757025377258263787c820376f68273778b024373c5848377fc8223765082b3747383d377568253787c020375a80303760882d377250263739284c3778a824376f6027375070363728386c377fc022373fe044374ef837375c682f3787b820377560253778a0243760802d373c5048377fb8223747303d376f5827372fb85b377c10233787b02037506836374ea835368fc01d365aa02e362d505c3686781f3694e01c3663402a367e5021363f284236323853366db026366ae0273636d84c363c6845368fb81d363918493651b8333694d81c365eb82c3686701f365a982e367e48213663382a3670a025368fb01d366da826366ad827363ab0473694d01c3651b033368fa81d367098253694c81c3663302a365a902e36,
  0x3560613b8698253a9278223a96e8213a8e48233a7fb0273a5c38363a3fd84e3a6398323a36b85b3a50503e3a8a50243a5fc0343a4a50433a96e0213a61a0333a4b70423a8690253a4828453a8e40233a7c78283a7fa8273a40a84d3a35885d3a8a48243a6390323a5c30363a31c8643a2e186c3a8fc8213970f82a394b503f3992b81f3830e85d3877b026383bd84c388e2020385ec030384710403897981e3889d021385cd0313848303f383b104d383580553892b01f38749827386ee829388e1820385928333877a8263865302b3787f8203772802637759825377ff8223767982a3796081d379b601c373b98493758c8313747503d3723a87a3796001d3787f020374b003a377ff0223730e05937759025374c5039376f88273765282b379b581c3767902a3778d0243795f81d3787e820377fe8223783c821379b501c3758c031372c6062375088363775882537727026376f80273765202b37329056371948ac3767882a3795f01d374af83a3747483d3778c8243738784d374c48393787e020379b481c377fe0223752083537,
  0x53b8433d47004f3d8fd0273d4ac84b3d27388f3d88c8293d3b085f3d9790253d2e58793d6260393d4cd0493d53b0433d88c0293d9788253d4ac04b3d77482f3d3c485d3d1419173d4070573d6258393d88b8293d7c902d3d4cc8493d3b005f3d77402f3d4ef0473d88b0293d7c882d3d4ab84b3d77382f3d88a8293d4cc0493d5188423c9578243c6dd0313c36e8623c89f8273c74f82e3c3dd8573c7d202b3c7a482c3c3e90563c77902d3c3bc85a3c99b8233c8680283c8ff0243b52403f3b78802b3b7e60293b3f30523b38f05b3b8188283b67a0323b8858263b75c02c3b57d03b3b84d8273b2c48753b9860223b61c0353b46f8493b8fe8243b63a0343b31d0683b7e58293b8c00253b8180283b46004a3b40c0503b8850263b52383f3b3e68533b9858223b75b82c3b8fe0243b4b10453b61b8353b57c83b3b3248673b4e78423b8bf8253b2ea86f3b8178283b56503c3b8848263b9850223b84c8273b38e85b3b46f0493b8fd8243b75b02c3b52303f3b8bf0253b9848223b8840263b8170283b40b8503b36805f3b61b0353b,
  0x81582f3f63a83d3f8a282c3f97f8283f7730333f5ab8433f4cf04f3f81502f3f3ea8613f6aa0393f7c08313f60783f3f4b08513f97f0283f8a202c3f36c06f3f7728333f7088363f5810453f97e8283f81482f3f2fd87f3f8a182c3f5ab0433f7c00313f4ee84d3f4ce84f3f60703f3f66f83b3f72a0353f39506a3f7080363f5338493f8a102c3f81402f3f3ea0613f7bf8313f5aa8433f86f82d3f7298353f8a082c3f4ee04d3f66f03b3f65383c3f90982a3f7bf0313f3df8623f5330493f38c06b3f86f02d3f8a002c3f7290353f39486a3f26309f3f90902a3f7070363f3e98613f66e83b3f7be8313f63883d3f4ed84d3f45c8573f1de8cb3f86e82d3f2cf8873f99f0263e4cf84c3e40485b3e88082b3e84f02c3e7f282e3e5cd83f3e8ea8293e7c702f3e99e8263e7078343e63203b3e3190763e36a86b3e88e0293d4ce0493d2c307f3d74e8303d47084f3d7f882c3d97a8253d53c0433d29e0863d7038323d6270393d4ad04b3d2568963d88d8293d97a0253d7f802c3d74e0303d3a70603d4cd8493d88d0293d6268393d,
  0x4a5863443ee875449050334485d0374467a8474459c05244713841444e485e4463704a44569055449628314451c05a442758bb4459b852443bd07b444bd861443ee0754478983d4496203144883836445ad051444e405e446dc84344568855449618314459b0524478903d442830b744883036444a48634463604a443fc86f437a103a4372303e4370603f4380b8374396a02f43907831436ce841435250564336e081437e683843882034433a80794380e035426ff83d426ab840426470444288983242466861426190464252485342505855425c484a4271d03c4280d8354256704f4259e04941636842418ea02e41752838416d583c417bc835414b6857415db8464198902b4195182c416f303b416680404185e0314180a033418b902f4146885d418e982e41752038413a9070415678494089382e4092c82b408f702c407bc033403de066406af83b406cd03a406118414074f0343f3a78683f36c86f3f67103b3f81602f3f9be8273f8a302c3f5ac0433f3240793f9800283f40005f3f2000be3f5968443f52284a3f6aa8393f,
  0x6d90584c64785d4b7af04c4b71f0524b38f8a44b7358514b96b03e4b4b587c4b6f38544b6050614b81c0484b56806c4b96a83e4b77c04e4b59d0684b7350514b81b8484b6048614b57b8674a70f0504a7a184a4a7f40474a8f683f4a63485b4a86d8434a6cd8534a96903c4a7d78484a66a8584a64605a4a4b48784a6580594a4aa8794a5890664a98c039494c6072493dc08d4958d8624975a84a494e706f49571064498008444939a897498eb83d4991183c4961d0594998b83949666855494d08714972884c4975a04a493250ad4988004049800044498eb03d4947587a4991103c494888784937709d4996103a4958d062492c68c44998b039494c5872494ec86b487dd043486d784d484a98714871e84a48645854487a2845485fc8584899d835477d7041473aa88b4764a851477b88424785a83d4759985b478f0839477628454781683f4799d035475258634740307f472018fe478ee037464f60634685303b4663784f46754843467360424539b084453de87b458a7037458d0036455e005145569855447cc03b443e607644,
  0x8cb055534658aa5370d06a5359e8855357488953901053532f08f75298d84c5279006052600079522761275271e06652913050524898a05296d84d527b905e523dc8bc5294e84e523ec8b95266c871527550635298d04c5296604b517d505a5170c864514b30965198684a514ab097518cf8505181a05751613874518ec04f5177f85e518640545164b0705159807e514e5090519a78495196584b5184a855512c38ff517d8057505e20745099c84750959049509bf846505d507550887850506f485f4f6ac8634f5708764e5888744e7a40544e51807e4e70d85b4e66b0644e7608574e7bb8534e5ff86b4e72185a4e8ca8494e5d586e4e8058504e85584d4e61c8694e57c0754e7a38544e7bb0534e3ae8a94d7fa04e4d5fb8684d3fd09c4d6198664d51987a4d8a40484d84b84b4d6b085d4d40389b4d9490434d96d0424d8e30464d6d605b4d38e0af4d36b0b64d7518554d6488634d7c68504d7f984e4d7430534c8dd0444c46e8884c6168634c58786d4c67b05d4c5cb8684c89c0464c7888504c5320744c80904b4c7d384d4c,
  0x7a30775a5318aa598688695981986d596d80815959f89d5999885c595f70945980686e5985406a59902062596b0084594e08b55966588a594f58b25995685c5886c066585060ab5881a86a582ee925585ec891587bd06f589828585765708457717876573558fb5788a062578e705e578ff85d578cf05f57967059574b38b257849065575328a157778870574ec0aa5799e0575773687457982058576b187d5759d895578e685e57966859578ce85f57632887573ed8d5576db87a57848865576568845794b85a5785d864579818585780b068578e605e578ce05f578890625764a085575cf090576b107d574eb8aa5794b05a5798105857656084578e585e5780a868576d50775690885a568a605e565c408d56861861567be069563df0d256958057566f2875564e58a65690805a568b105b5572006f556f0072553900de5588105d5566e07b557d4865553db8cd55987053558e2859558b085b556b38765558708b5473f86a548ef0565499a85054667078546dc0705460088054751069543a88d2546718745384e05a537f385e53,
  0x7a2096638e00816381008e6377b8996392887d636278ba6398a078634ed0e36266d0ae62781095626480b2625cb0c16292a07a6257b0cc628df87e62965077624b28ee628f187d625740cd62376143626f18a1624b78ed62888883627808956292987a628df07e625ac8c5627f3089613f991261900079618500836170689b6189307f61819083607db88760849880605d40b6605ed0b36086b07e606188ae6085a07f607af88a607508916066d8a5605dc0b5606468a96059c8bd605860c0607db087607f48825f6ac09b5f75588d5f7d58845f89e0785f9aa06b5f7b78865f96986b5e9af0685e6ce0945e80e87d5e61a8a55e6f20915e4e38ce5e7b00835e91286f5e5718b95e95306c5e56a0ba5e45c0e75e8528795e7918825d5f68a55d40c8f35d71408b5d5190c15d4040f55d5970b05d7008895c7610825c9b08635c7cc87b5c9678665c6450995c3229325c80f8775c86a0725c9500675c9978645c9550645b8550705b8f90685b5858a95b71f8835b8b886b5b59f0a65b8cd86a5b8e90665a5dd09b5a9ab05e5a67208d5a,
  0x51a90e6b3ed15f6b81b0aa6b9018996b7408be6b6fe8c16a4b411f6a6ae8ca6a6f50c26a8620a16a8e10986a8f00976a8548a26a8a689c6a7d88ac6a6f10be697210b9695dc8e16996b88c6994988e696310d5693189aa697d98a86989e899697538b4698f8893697cd8a9695310fe6984b09f6995a08d697348b769928090697208b9698e88946988189b698f8093697d90a8696380d4697cd0a96995988d6989d899698e8094699a0086684d010c6886e0996873d8ae676160cf676ec0b66761d8ce677d30a16780609d677f909e676d88b8676cf0b967954887675990e1676f40b1667bd89f667d6899658f3086656728ba656b30b36559a8d66553c8e5659ab87c6586288f655868d9658f4083648d1885649058826479109b647b70986476009f6485108d648f3883647058a76498887b648d108564808092647540a0643aa1406489c8856373409f6339a13e638f2880636b28ab6394f87b634df8eb6399f877638e08816386b8886392907d636f08a5638f20806384c08a635880cf632c419e6394f07b6371c8a16398a87863,
  0x8f50cb7875c8f7788de8cd7870c102785fb130787d60e8786af110789528bf7787a8d2778050de775cc933779520bf775db130778048de777228f5767f20dc768f60bf754eb15c758de0c1757818e4755e1923758638cc7584e8ce758f58bf759ae8ad749840b0747400e7748d08be747048e5729968a4718538b9709b009f709a08a0706ab0e7708f48ac705e1106708828b57077a0ce704fc135708cd0af709558a57086c8af6e6318ee6e4891456e9aa8956d99a0966d8928a86d63c0e76d94a89b6d4d112b6d9898976d7180cb6d5d48f76d7800c06d92c09d6d8e38a26d9998966d5e08f56d94a09b6d6498e56d89f0a76d9a98956d9990966d7620c36d6660e16d5899046d6130ed6d6578e36d8f10a16d70e8cc6d9688996d8520ad6d6490e56d7d28b86d7618c36d95889a6d9880976d9680996d70e0cc6d86a8ab6d8518ad6d92a89d6d9980966d7050cd6d9878976d6678dc6c7148c76c4e01216c8560a96c8010b06c5cc0f36c7b38b36b9028996b6128e36b6358de6b6ff0c56b80f0ab6b59a0f66b6350de6b6120e36b,
  0x99b316db809b9cd9983257c27dcaaabd9b6a21bc7da281b89071f6b09571b8a98a59bba497b194a496f196a49c117da276e9f4a28631b5a184f9b9a18079b59e8941999e6d02039e8e798a9e75d1ce9c88698f9c6d99e99b8ee9779b84a188999069689988717d9966b9fa998a9977998ec96c998cc166974662cc977da9919790615d979a1942969c093e967041b3958be95d956ef9b8959c012f938cc94a928aa14a916041c48e88613f8e85093c8c8f79258c7239708c7b114a8a7d41398896c904889bf0f7879a10fa87700152868e510a869a80f5867dc12d8699c0f28575013e857221468589490f859838f0847b9918818f98f1816ef132808ef8e97f8a38f17f9560df7f9970d57e8950ee7e59896d7e79090e7e9a20d47e66c13e7e86d0ee7d8b80e67d5921687d8cb8e47d9538d77d9808d37d9af8cf7d8880eb7d71c11a7d76d9097c5979607c7b80ff7c6181437c9120d97c9540d37c4aa1a67c8dd8de7c6ee11c7c98c8ca7b6d711a7b7799027b6d691a7b5fd1427b7b08f67a8070e77996c0c1786cf90b789008ca78
]

set_option maxRecDepth 200000 in
private lemma sweep_ok :
    (sweepAll queryChunks initState).map SweepState.seen = some (((1 <<< 5000) - 1) <<< 1) := by
  decide +kernel

private lemma bit_mask_range (N n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ N) :
    (((1 <<< N) - 1) <<< 1).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  omega

lemma main_proof : OMA.R_OeisA238902_conjecture_2_R1.H1 := by
  cases h : sweepAll queryChunks initState with
  | none =>
    have := sweep_ok
    rw [h] at this
    simp at this
  | some st =>
    have hseen : st.seen = ((1 <<< 5000) - 1) <<< 1 := by
      have := sweep_ok
      rw [h] at this
      simpa using this
    have hv := sweepAll_valid queryChunks initState st initState_valid h
    intro n hn0 hn5000
    apply hv.2.2.2.2.2.2 n
    rw [hseen]
    exact bit_mask_range 5000 n hn0 hn5000

end OeisA238902H1

theorem OMA.solution : OMA.R_OeisA238902_conjecture_2_R1.H1 :=
  OeisA238902H1.main_proof
