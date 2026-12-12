import OMAReductions.R_oeis_a237837_R1

/-!
A checked chain of overlapping prime-centered intervals establishes the bound
through 32768. Beyond that point, consecutive primes either stay within one
logarithmic band or straddle its right endpoint. In the latter case, the
allowed distance increases at the endpoint.
-/

namespace OMA.R_oeis_a237837_R1_H1_R1

private def gcdTest (b blocker n : ℕ) : Bool :=
  decide (b < n ∧ n < (b + 1)^2 ∧ n.gcd blocker = 1)

private theorem gcdTest_spec {b blocker n : ℕ} (hb : 1 ≤ b)
    (hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ b → d ∣ blocker) (hfac : blocker ∣ b.factorial)
    (hlo : b < n) (hhi : n < (b + 1)^2) : gcdTest b blocker n = true ↔ n.Prime := by
  constructor
  · intro hh
    have hcop := (of_decide_eq_true hh : b < n ∧ n < (b + 1)^2 ∧ n.gcd blocker = 1).2.2
    by_contra hn
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hb' : n.minFac ≤ b := by
      by_contra! h
      nlinarith only [hle, hhi, Nat.pow_le_pow_left (show b + 1 ≤ n.minFac by omega) 2]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hdiv _ hmin.pos hb')
    rw [hcop] at hd
    exact hmin.not_dvd_one hd
  · intro hn
    exact decide_eq_true ⟨hlo, hhi, (hn.coprime_factorial_of_lt hlo).coprime_dvd_right hfac⟩

private def blocker64 : ℕ := 1182266884102822267511361600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker64_checked :
    ((List.range 64).all fun j => decide ((j + 1) ∣ blocker64)) = true := by decide

private theorem div_blocker64 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 64) : d ∣ blocker64 := by
  have h := List.all_eq_true.mp blocker64_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker64_dvd : blocker64 ∣ (64 : ℕ).factorial := by decide

private def blocker256 : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker256_checked :
    ((List.range 256).all fun j => decide ((j + 1) ∣ blocker256)) = true := by decide

private theorem div_blocker256 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 256) : d ∣ blocker256 := by
  have h := List.all_eq_true.mp blocker256_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker256_dvd : blocker256 ∣ (256 : ℕ).factorial := by decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime
  else if n ≤ 4096 then gcdTest 64 blocker64 n
  else gcdTest 256 blocker256 n

private theorem primeTest_spec {n : ℕ} (hn : n ≤ 65536) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with h64 h4096
  · exact decide_eq_true_iff
  · exact gcdTest_spec (by decide) div_blocker64 blocker64_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker256 blocker256_dvd (by omega) (by omega)

private def bound (n : ℕ) : ℕ := 18 + 2 * (Nat.log 2 (n / 40)) ^ 2 / 3

private theorem bound_mono : Monotone bound := by
  intro x y h
  have hl : Nat.log 2 (x / 40) ≤ Nat.log 2 (y / 40) :=
    Nat.log_mono_right (Nat.div_le_div_right h)
  exact Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hl 2))) 18

private def Good (y : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ y - p < bound y

private theorem covered {p y : ℕ} (hp : p.Prime) (hpy : p ≤ y) (hy : y < p + bound p) :
    Good y := by
  refine ⟨p, hp, hpy, ?_⟩
  exact (show y - p < bound p by omega).trans_le (bound_mono hpy)

private def checkChain (p last : ℕ) : List ℕ → Bool
  | [] => p == last
  | q :: qs => decide (p < q ∧ q ≤ p + bound p ∧ q ≤ 65536) &&
      primeTest q && checkChain q last qs

private theorem chain_cover {l : List ℕ} {p last y : ℕ} (hp : p.Prime)
    (h : checkChain p last l = true) (hy : p ≤ y) (hend : y < last + bound last) : Good y := by
  induction l generalizing p with
  | nil =>
    have he : p = last := beq_iff_eq.mp h
    subst last
    exact covered hp hy hend
  | cons q qs ih =>
    simp only [checkChain, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, hq, hqu⟩, hprime⟩, hrest⟩ := h
    by_cases hyq : y < q
    · exact covered hp hy (hyq.trans_le hq)
    · exact ih ((primeTest_spec hqu).mp hprime) hrest (by omega)

private def endpoints : Array ℕ := #[2, 593, 1361, 2273, 3347, 4523, 5791, 7193, 8609, 10009, 11657, 13441, 15137, 16843, 18593, 20297, 22349, 24443, 26513, 28621, 30713, 32719]

private def chain (i : ℕ) : List ℕ :=
  match i with
  | 0 => [19, 37, 53, 71, 89, 107, 113, 131, 149, 167, 181, 199, 211, 229, 241, 257, 277, 293, 313, 331, 353, 373, 397, 421, 443, 467, 491, 509, 523, 547, 571, 593]
  | 1 => [617, 641, 661, 683, 709, 733, 761, 787, 811, 839, 863, 887, 911, 937, 953, 977, 997, 1021, 1049, 1069, 1097, 1123, 1151, 1171, 1193, 1217, 1237, 1259, 1283, 1307, 1327, 1361]
  | 2 => [1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131, 2161, 2179, 2213, 2243, 2273]
  | 3 => [2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557, 2591, 2633, 2671, 2713, 2753, 2791, 2833, 2861, 2903, 2939, 2971, 3011, 3049, 3089, 3121, 3163, 3203, 3229, 3271, 3313, 3347]
  | 4 => [3389, 3413, 3449, 3491, 3533, 3571, 3613, 3643, 3677, 3719, 3761, 3803, 3833, 3863, 3889, 3931, 3967, 4007, 4049, 4091, 4133, 4159, 4201, 4243, 4283, 4297, 4339, 4373, 4409, 4451, 4493, 4523]
  | 5 => [4561, 4603, 4643, 4679, 4721, 4759, 4801, 4831, 4871, 4909, 4951, 4993, 5023, 5059, 5101, 5119, 5153, 5197, 5237, 5281, 5323, 5351, 5399, 5449, 5483, 5531, 5581, 5623, 5669, 5717, 5749, 5791]
  | 6 => [5839, 5881, 5927, 5953, 5987, 6037, 6079, 6121, 6163, 6211, 6257, 6301, 6343, 6389, 6427, 6473, 6521, 6571, 6619, 6661, 6709, 6737, 6781, 6829, 6871, 6917, 6967, 7013, 7057, 7103, 7151, 7193]
  | 7 => [7243, 7283, 7333, 7369, 7417, 7459, 7507, 7549, 7591, 7639, 7687, 7727, 7759, 7793, 7841, 7883, 7933, 7963, 8011, 8059, 8101, 8147, 8191, 8237, 8287, 8329, 8377, 8423, 8467, 8513, 8563, 8609]
  | 8 => [8647, 8693, 8741, 8783, 8831, 8867, 8893, 8941, 8971, 9013, 9059, 9109, 9157, 9203, 9241, 9283, 9323, 9371, 9421, 9467, 9511, 9551, 9601, 9649, 9697, 9743, 9791, 9839, 9887, 9931, 9973, 10009]
  | 9 => [10039, 10079, 10111, 10159, 10193, 10243, 10303, 10357, 10399, 10459, 10513, 10567, 10627, 10687, 10739, 10799, 10859, 10909, 10957, 11003, 11059, 11119, 11177, 11213, 11273, 11329, 11383, 11443, 11503, 11551, 11597, 11657]
  | 10 => [11717, 11777, 11833, 11887, 11941, 11987, 12043, 12101, 12161, 12211, 12269, 12329, 12379, 12437, 12497, 12553, 12613, 12671, 12721, 12781, 12841, 12899, 12959, 13009, 13063, 13121, 13177, 13229, 13267, 13327, 13381, 13441]
  | 11 => [13499, 13553, 13613, 13669, 13729, 13789, 13841, 13901, 13933, 13967, 14011, 14071, 14107, 14159, 14207, 14251, 14303, 14347, 14407, 14461, 14519, 14563, 14621, 14669, 14723, 14783, 14843, 14897, 14957, 15017, 15077, 15137]
  | 12 => [15193, 15241, 15299, 15359, 15413, 15473, 15527, 15583, 15643, 15683, 15739, 15797, 15823, 15881, 15937, 15991, 16033, 16091, 16141, 16193, 16253, 16301, 16361, 16421, 16481, 16529, 16573, 16633, 16693, 16747, 16787, 16843]
  | 13 => [16903, 16963, 17021, 17077, 17137, 17191, 17239, 17299, 17359, 17419, 17477, 17519, 17579, 17627, 17683, 17737, 17791, 17851, 17911, 17971, 18013, 18061, 18121, 18181, 18233, 18289, 18341, 18401, 18461, 18521, 18553, 18593]
  | 14 => [18637, 18691, 18749, 18803, 18859, 18919, 18979, 19037, 19087, 19141, 19183, 19237, 19289, 19333, 19391, 19447, 19507, 19559, 19609, 19661, 19717, 19777, 19819, 19867, 19927, 19979, 20029, 20089, 20149, 20201, 20261, 20297]
  | 15 => [20357, 20411, 20443, 20483, 20551, 20611, 20681, 20753, 20809, 20879, 20947, 21019, 21089, 21157, 21227, 21283, 21347, 21419, 21491, 21563, 21617, 21683, 21751, 21821, 21893, 21961, 22031, 22093, 22159, 22229, 22291, 22349]
  | 16 => [22409, 22481, 22549, 22621, 22691, 22751, 22817, 22877, 22943, 23011, 23081, 23143, 23209, 23279, 23339, 23399, 23459, 23531, 23603, 23671, 23743, 23813, 23879, 23929, 24001, 24071, 24137, 24203, 24251, 24317, 24379, 24443]
  | 17 => [24509, 24571, 24631, 24697, 24767, 24821, 24889, 24953, 25013, 25073, 25127, 25189, 25261, 25321, 25391, 25463, 25523, 25589, 25657, 25717, 25771, 25841, 25913, 25981, 26053, 26119, 26189, 26261, 26321, 26393, 26459, 26513]
  | 18 => [26573, 26641, 26713, 26783, 26849, 26921, 26993, 27061, 27127, 27197, 27259, 27329, 27397, 27457, 27529, 27583, 27653, 27701, 27773, 27827, 27893, 27961, 28031, 28099, 28163, 28229, 28297, 28351, 28411, 28477, 28549, 28621]
  | 19 => [28687, 28759, 28817, 28879, 28949, 29021, 29077, 29147, 29209, 29269, 29339, 29411, 29483, 29537, 29599, 29671, 29741, 29803, 29873, 29927, 29989, 30059, 30119, 30187, 30259, 30323, 30391, 30449, 30517, 30577, 30649, 30713]
  | 20 => [30781, 30853, 30911, 30983, 31051, 31123, 31193, 31259, 31327, 31397, 31469, 31541, 31607, 31667, 31729, 31799, 31859, 31907, 31973, 32029, 32099, 32159, 32213, 32261, 32327, 32381, 32443, 32507, 32579, 32647, 32719]
  | _ => []

private def checkBlock (i : ℕ) : Bool :=
  decide (endpoints[i]! ≤ 65536) && (primeTest endpoints[i]! &&
    checkChain endpoints[i]! endpoints[i+1]! (chain i))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock0 : checkBlock 0 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock1 : checkBlock 1 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock2 : checkBlock 2 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock3 : checkBlock 3 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock4 : checkBlock 4 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock5 : checkBlock 5 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock6 : checkBlock 6 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock7 : checkBlock 7 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock8 : checkBlock 8 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock9 : checkBlock 9 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock10 : checkBlock 10 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock11 : checkBlock 11 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock12 : checkBlock 12 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock13 : checkBlock 13 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock14 : checkBlock 14 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock15 : checkBlock 15 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock16 : checkBlock 16 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock17 : checkBlock 17 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock18 : checkBlock 18 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock19 : checkBlock 19 = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem checkedBlock20 : checkBlock 20 = true := by decide

private theorem checkedBlock (i : ℕ) (hi : i < 21) : checkBlock i = true := by
  interval_cases i
  · exact checkedBlock0
  · exact checkedBlock1
  · exact checkedBlock2
  · exact checkedBlock3
  · exact checkedBlock4
  · exact checkedBlock5
  · exact checkedBlock6
  · exact checkedBlock7
  · exact checkedBlock8
  · exact checkedBlock9
  · exact checkedBlock10
  · exact checkedBlock11
  · exact checkedBlock12
  · exact checkedBlock13
  · exact checkedBlock14
  · exact checkedBlock15
  · exact checkedBlock16
  · exact checkedBlock17
  · exact checkedBlock18
  · exact checkedBlock19
  · exact checkedBlock20

private theorem coveredBlocks (i : ℕ) (hi : i ≤ 21) {y : ℕ} (hy : 2 ≤ y)
    (hend : y < endpoints[i]! + bound endpoints[i]!) : Good y := by
  induction i with
  | zero =>
    have hfirst : endpoints[0]! = 2 := by decide
    rw [hfirst] at hend
    exact covered Nat.prime_two hy hend
  | succ i ih =>
    by_cases h : y < endpoints[i]!
    · exact ih (by omega) (h.trans_le (Nat.le_add_right _ _))
    · obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.mp (checkedBlock i (by omega))
      have hcap := (of_decide_eq_true hp : endpoints[i]! ≤ 65536)
      obtain ⟨hprime, hc⟩ := Bool.and_eq_true_iff.mp hb
      exact chain_cover ((primeTest_spec hcap).mp hprime) hc (by omega) hend

/-- The complete checked lower range. -/
theorem finite_cases {y : ℕ} (hy : 2 ≤ y) (hu : y ≤ 32768) : Good y := by
  have hlast : 32768 < endpoints[21]! + bound endpoints[21]! := by decide
  exact coveredBlocks 21 (by decide) hy (hu.trans_lt hlast)

private def edge (p : ℕ) : ℕ := 40 * 2 ^ (Nat.log 2 (p / 40) + 1)

private theorem before_edge (p : ℕ) : p < edge p := by
  have hl := Nat.lt_pow_succ_log_self (b := 2) (by decide) (p / 40)
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 40)).mp hl |>.trans_le (by simp [edge, Nat.mul_comm])

private def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

private theorem enclosing (y : ℕ) (hy : 32749 ≤ y) :
    ∃ p q : ℕ, 32749 ≤ p ∧ p ≤ y ∧ y < q ∧ Consecutive p q := by
  have hseed : (32749 : ℕ).Prime := (primeTest_spec (by decide)).mp (by decide)
  let p := Nat.findGreatest Nat.Prime y
  have hp := Nat.findGreatest_spec hy hseed
  have hpY := Nat.findGreatest_le (P := Nat.Prime) y
  have hp0 := Nat.le_findGreatest hy hseed
  have he : ∃ q : ℕ, y < q ∧ q.Prime := by
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (y + 1)
    exact ⟨q, hq, hqp⟩
  let q := Nat.find he
  obtain ⟨hqY, hq⟩ := Nat.find_spec he
  refine ⟨p, q, hp0, hpY, hqY, hp, hq, hpY.trans_lt hqY, ?_⟩
  intro r hpr hrq hr
  by_cases hry : r ≤ y
  · exact (not_lt_of_ge (Nat.le_findGreatest hry hr)) hpr
  · exact (not_lt_of_ge (Nat.find_min' he (show y < r ∧ r.Prime from ⟨by omega, hr⟩))) hrq

/-- Consecutive prime gaps terminating in the current logarithmic band. -/
def H1 : Prop := ∀ p q : ℕ, 32749 ≤ p → Consecutive p q → q ≤ edge p → q - p ≤ bound p

/-- The two pieces of a gap straddling the next logarithmic boundary. -/
def H2 : Prop := ∀ p q : ℕ, 32749 ≤ p → Consecutive p q → edge p < q →
  edge p - p ≤ bound p ∧ q - p ≤ bound (edge p)

theorem main : H1 → H2 → OMA.R_oeis_a237837_R1.H1 := by
  intro hWithin hAcross y hy
  change Good y
  by_cases hf : y ≤ 32768
  · exact finite_cases hy hf
  obtain ⟨p, q, h0, hpy, hyq, hpq⟩ := enclosing y (by omega)
  by_cases hq : q ≤ edge p
  · have hgap := hWithin p q h0 hpq hq
    exact covered hpq.1 hpy (by omega)
  have he : p < edge p := before_edge p
  obtain ⟨hbefore, hafter⟩ := hAcross p q h0 hpq (by omega)
  by_cases hye : y < edge p
  · exact covered hpq.1 hpy (by omega)
  refine ⟨p, hpq.1, hpy, (show y - p < bound (edge p) by omega).trans_le ?_⟩
  exact bound_mono (by omega)

end OMA.R_oeis_a237837_R1_H1_R1
