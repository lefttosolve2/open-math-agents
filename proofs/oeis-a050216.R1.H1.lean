import OMAReductions.R_oeis_a050216_R1
import Mathlib

/-!
For 2 ≤ n ≤ 100 four explicit primes strictly between prime(n)^2 and prime(n+1)^2 are
tabulated. The kernel checks the list of the first 102 primes (trial division and a running
prime count) and the primality and position of the witnesses.
-/

namespace A050216Bounded

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private def pcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => pcount n + (if sieve n then 1 else 0)

private theorem pcount_eq (n : ℕ) : pcount n = Nat.count Nat.Prime n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pcount, Nat.count_succ, ih]
    by_cases h : n.Prime
    · rw [if_pos h, if_pos ((sieve_spec n).mpr h)]
    · have hs : sieve n = false := by
        rcases hb : sieve n with _ | _
        · rfl
        · exact absurd ((sieve_spec n).mp hb) h
      rw [if_neg h, hs]
      rfl

/-- The first 102 primes: entry `k - 1` is `prime(k)`. -/
private def pl : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
    401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557]

/-- Four primes strictly between `prime(n)^2` and `prime(n+1)^2`, for `n = 2, ..., 100`. -/
private def wit : List (List ℕ) :=
  [[], [], [11, 13, 17, 19], [29, 31, 37, 41], [53, 59, 61, 67], [127, 131, 137, 139], [173,
    179, 181, 191], [293, 307, 311, 313], [367, 373, 379, 383], [541, 547, 557, 563], [853, 857,
    859, 863], [967, 971, 977, 983], [1373, 1381, 1399, 1409], [1693, 1697, 1699, 1709], [1861,
    1867, 1871, 1873], [2213, 2221, 2237, 2239], [2819, 2833, 2837, 2843], [3491, 3499, 3511,
    3517], [3727, 3733, 3739, 3761], [4493, 4507, 4513, 4517], [5051, 5059, 5077, 5081], [5333,
    5347, 5351, 5381], [6247, 6257, 6263, 6269], [6899, 6907, 6911, 6917], [7927, 7933, 7937,
    7949], [9413, 9419, 9421, 9431], [10211, 10223, 10243, 10247], [10613, 10627, 10631, 10639],
    [11467, 11471, 11483, 11489], [11887, 11897, 11903, 11909], [12781, 12791, 12799, 12809],
    [16139, 16141, 16183, 16187], [17167, 17183, 17189, 17191], [18773, 18787, 18793, 18797],
    [19333, 19373, 19379, 19381], [22229, 22247, 22259, 22271], [22807, 22811, 22817, 22853],
    [24659, 24671, 24677, 24683], [26573, 26591, 26597, 26627], [27893, 27901, 27917, 27919],
    [29947, 29959, 29983, 29989], [32051, 32057, 32059, 32063], [32771, 32779, 32783, 32789],
    [36493, 36497, 36523, 36527], [37253, 37273, 37277, 37307], [38821, 38833, 38839, 38851],
    [39607, 39619, 39623, 39631], [44531, 44533, 44537, 44543], [49739, 49741, 49747, 49757],
    [51539, 51551, 51563, 51577], [52453, 52457, 52489, 52501], [54293, 54311, 54319, 54323],
    [57131, 57139, 57143, 57149], [58099, 58109, 58111, 58129], [63029, 63031, 63059, 63067],
    [66067, 66071, 66083, 66089], [69191, 69193, 69197, 69203], [72367, 72379, 72383, 72421],
    [73453, 73459, 73471, 73477], [76733, 76753, 76757, 76771], [78977, 78979, 78989, 79031],
    [80107, 80111, 80141, 80147], [85853, 85889, 85903, 85909], [94253, 94261, 94273, 94291],
    [96731, 96737, 96739, 96749], [97973, 97987, 98009, 98011], [100493, 100501, 100511,
    100517], [109567, 109579, 109583, 109589], [113591, 113621, 113623, 113647], [120413,
    120427, 120431, 120473], [121843, 121853, 121867, 121883], [124633, 124643, 124669, 124673],
    [128903, 128923, 128939, 128941], [134699, 134707, 134731, 134741], [139133, 139169, 139177,
    139187], [143651, 143653, 143669, 143677], [146701, 146719, 146743, 146749], [151337,
    151339, 151343, 151357], [157627, 157637, 157639, 157649], [160807, 160813, 160817, 160829],
    [167309, 167311, 167317, 167329], [175573, 175601, 175621, 175631], [177257, 177269, 177283,
    177301], [185767, 185789, 185797, 185813], [187507, 187513, 187531, 187547], [192737,
    192743, 192749, 192757], [196271, 196277, 196279, 196291], [201611, 201623, 201629, 201653],
    [208877, 208889, 208891, 208907], [212557, 212561, 212573, 212579], [214373, 214381, 214391,
    214399], [218107, 218111, 218117, 218131], [229459, 229469, 229487, 229499], [237173,
    237179, 237203, 237217], [241093, 241117, 241127, 241141], [249017, 249037, 249059, 249079],
    [253013, 253049, 253063, 253081], [259099, 259121, 259123, 259151], [271451, 271463, 271471,
    271483], [273551, 273569, 273601, 273613], [292693, 292703, 292709, 292711]]

set_option maxRecDepth 100000 in
private theorem primes_ok : ∀ j : ℕ, j < 102 →
    sieve (pl.getD j 0) = true ∧ pcount (pl.getD j 0) = j := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wit_ok : ∀ n : ℕ, n < 101 → 2 ≤ n →
    (wit.getD n []).length = 4 ∧ (wit.getD n []).Nodup ∧
      ∀ q ∈ wit.getD n [], sieve q = true ∧ pl.getD (n - 1) 0 ^ 2 < q ∧ q < pl.getD n 0 ^ 2 := by
  decide +kernel

private theorem pr_eq (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 102) :
    OMA.S_oeis_a050216.pr k = pl.getD (k - 1) 0 := by
  obtain ⟨hs, hc⟩ := primes_ok (k - 1) (by omega)
  show Nat.nth Nat.Prime (k - 1) = _
  conv_lhs => rw [← hc, pcount_eq]
  exact Nat.nth_count ((sieve_spec _).mp hs)

theorem bounded : OMA.R_oeis_a050216_R1.H1 := by
  intro n h2 h100
  obtain ⟨hlen, hnd, hall⟩ := wit_ok n (by omega) h2
  unfold OMA.S_oeis_a050216.a
  rw [if_neg (by omega), pr_eq n (by omega) (by omega), pr_eq (n + 1) (by omega) (by omega),
    Nat.add_sub_cancel]
  have hsub : ((wit.getD n []).toFinset : Set ℕ) ⊆
      {q : ℕ | q.Prime ∧ pl.getD (n - 1) 0 ^ 2 < q ∧ q < pl.getD n 0 ^ 2} := by
    intro q hq
    rw [Finset.mem_coe, List.mem_toFinset] at hq
    obtain ⟨h1, h2', h3⟩ := hall q hq
    exact ⟨(sieve_spec q).mp h1, h2', h3⟩
  have hfin : {q : ℕ | q.Prime ∧ pl.getD (n - 1) 0 ^ 2 < q ∧ q < pl.getD n 0 ^ 2}.Finite :=
    (Set.finite_Iio (pl.getD n 0 ^ 2)).subset fun q hq => hq.2.2
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, hlen] at hle
  exact hle

end A050216Bounded

theorem OMA.solution : OMA.R_oeis_a050216_R1.H1 := A050216Bounded.bounded
