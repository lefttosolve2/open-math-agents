import OMAReductions.R_oeis_a339185_R1_H1_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime

/-!
Explicit consecutive-prime windows for OEIS A339185.
Starting primes: https://oeis.org/A339185 (Bergot and Israel).
The symbolic prime-count argument and windows 9..14 follow @ilpoli's
LTS notes #2055720, #2055722, #2055723 on this target (2026-12-09).
Credit: @hatoo for verification and additional certificates for 15..20.
The primality, complete prime intervals, and sum factorizations are checked
by the Lean kernel; no numerical prime rank is assumed.
-/

open scoped BigOperators
open OMA.S_oeis_a339185

namespace A339185Windows

private def primesIn (a b : ℕ) : Finset ℕ :=
  @Finset.filter ℕ Nat.Prime Nat.decidablePrime' (Finset.Ico a b)

/-- Certify a whole prime interval using one proper divisor for each omitted integer. -/
private theorem interval_certificate (a b : ℕ) (ps : Finset ℕ) (ds : Array ℕ)
    (hp : ∀ p ∈ ps, p.Prime)
    (hr : ∀ p ∈ ps, a ≤ p ∧ p < b)
    (hc : ∀ j : Fin (b - a),
      a + j.val ∈ ps ∨
        (1 < ds[j.val]! ∧ ds[j.val]! < a + j.val ∧
          (a + j.val) % ds[j.val]! = 0)) :
    primesIn a b = ps := by
  ext x
  simp only [primesIn, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha, hb⟩, hx⟩
    have h := hc ⟨x - a, by omega⟩
    simp only [Nat.add_sub_of_le ha] at h
    rcases h with h | ⟨hd1, hdx, hd⟩
    · exact h
    · have hdiv := (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero hd)
      omega
  · intro hx
    exact ⟨hr x hx, hp x hx⟩

private theorem count_add_card {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime a + (primesIn a b).card = Nat.count Nat.Prime b := by
  have hdis : Disjoint ((Finset.range a).filter Nat.Prime) (primesIn a b) := by
    rw [Finset.disjoint_left]
    simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    intro x h1 h2
    omega
  have hunion : (Finset.range a).filter Nat.Prime ∪ primesIn a b =
      (Finset.range b).filter Nat.Prime := by
    ext x
    simp only [primesIn, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hx : x.Prime <;> simp only [hx, and_true, and_false, or_false] <;> omega
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, ← hunion,
    Finset.card_union_of_disjoint hdis]

private theorem sum_consecutive {a b n : ℕ} (ha : a.Prime) (hab : a ≤ b)
    (hn : (primesIn a b).card = n) :
    consecSum (Nat.count Nat.Prime a) n = ∑ x ∈ primesIn a b, x := by
  let i := Nat.count Nat.Prime a
  let q (j : ℕ) := Nat.nth Nat.Prime (i + j)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount : i + n = Nat.count Nat.Prime b := by
    rw [← hn]
    exact count_add_card hab
  have himage : (Finset.range n).image q = primesIn a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, primesIn, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hlo : a ≤ q j := by
        rw [← Nat.nth_count ha]
        exact hmono.monotone (by dsimp [i]; omega)
      have hhi : q j < b := Nat.nth_lt_of_lt_count (by omega)
      exact ⟨⟨hlo, hhi⟩, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      have hcountLo : i ≤ Nat.count Nat.Prime x := Nat.count_monotone _ hlo
      have hcountHi : Nat.count Nat.Prime x < Nat.count Nat.Prime b := by
        calc
          Nat.count Nat.Prime x < Nat.count Nat.Prime (x + 1) := by
            rw [Nat.count_succ, if_pos hp]
            omega
          _ ≤ Nat.count Nat.Prime b := Nat.count_monotone _ (by omega)
      refine ⟨Nat.count Nat.Prime x - i, by omega, ?_⟩
      simpa only [q, Nat.add_sub_of_le hcountLo] using Nat.nth_count hp
  rw [← himage, Finset.sum_image]
  · rfl
  · intro j _ k _ hjk
    exact Nat.add_left_cancel (hmono.injective hjk)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window9 : ∃ i : ℕ, (consecSum i 9).primeFactorsList.length = 9 := by
  have hi : primesIn 23057 23132 = ({23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131} : Finset ℕ) := by
    apply interval_certificate 23057 23132 _ #[0, 61, 0, 1153, 7687, 887, 0, 31, 659, 607, 233, 79, 59, 769, 0, 103, 7691, 139, 71, 641, 491, 1049, 157, 577, 0, 3847, 563, 199, 19, 97, 0, 37, 2099, 2309, 179, 251, 3299, 1283, 149, 2887, 7699, 11549, 0, 11, 1777, 11551, 151, 19, 4621, 3851, 3301, 109, 7703, 2311, 191, 107, 797, 127, 67, 5779, 0, 3853, 379, 17, 367, 1051, 1217, 47, 37, 373, 593, 59, 229, 257, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 23057 23132).card = 9 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 23057 23132, x) = 207765 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 23057, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 23057) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 207765)
    (l := [3, 3, 3, 3, 3, 3, 3, 5, 19]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window10 : ∃ i : ℕ, (consecSum i 10).primeFactorsList.length = 10 := by
  have hi : primesIn 821 878 = ({821, 823, 827, 829, 839, 853, 857, 859, 863, 877} : Finset ℕ) := by
    apply interval_certificate 821 878 _ #[0, 137, 0, 103, 11, 59, 0, 23, 0, 83, 277, 13, 17, 139, 167, 19, 31, 419, 0, 7, 29, 421, 281, 211, 13, 47, 11, 53, 283, 17, 37, 71, 0, 61, 19, 107, 0, 13, 0, 43, 41, 431, 0, 3, 173, 433, 17, 31, 79, 29, 67, 109, 97, 23, 7, 73, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 821 878).card = 10 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 821 878, x) = 8448 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 821, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 821) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 8448)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window11 : ∃ i : ℕ, (consecSum i 11).primeFactorsList.length = 11 := by
  have hi : primesIn 405863 405990 = ({405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989} : Finset ℕ) := by
    apply interval_certificate 405863 405990 _ #[0, 1879, 81173, 202933, 251, 101467, 0, 163, 0, 25367, 3469, 547, 191, 227, 9439, 971, 701, 139, 2521, 22549, 13093, 3499, 27059, 233, 1163, 151, 36899, 1097, 5011, 127, 0, 1109, 11597, 449, 7121, 202949, 31223, 41, 0, 367, 135301, 1103, 81181, 67651, 5717, 101477, 379, 40591, 36901, 1301, 13997, 6547, 27061, 109, 0, 7517, 4019, 59, 503, 18451, 563, 33827, 1249, 11939, 53, 50741, 4561, 1933, 2963, 101483, 12301, 202967, 4273, 2819, 57991, 1201, 2879, 20297, 9901, 2333, 23879, 659, 97, 202973, 0, 33829, 0, 353, 1487, 6343, 83, 1187, 61, 101489, 135319, 271, 0, 199, 1297, 202981, 1049, 211, 1657, 6151, 0, 25373, 1033, 40597, 13999, 179, 929, 202987, 5413, 1637, 167, 953, 983, 383, 571, 4951, 2243, 4229, 81197, 617, 135329, 9227, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 405863 405990).card = 11 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 405863 405990, x) = 4465125 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 405863, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 405863) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 4465125)
    (l := [3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window12 : ∃ i : ℕ, (consecSum i 12).primeFactorsList.length = 12 := by
  have hi : primesIn 9013 9134 = ({9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133} : Finset ℕ) := by
    apply interval_certificate 9013 9134 _ #[0, 4507, 601, 23, 127, 167, 311, 41, 97, 347, 1289, 47, 19, 4513, 59, 61, 0, 43, 821, 1129, 3011, 4517, 139, 251, 1291, 4519, 131, 113, 0, 137, 0, 19, 67, 4523, 109, 29, 0, 181, 431, 73, 823, 503, 1811, 283, 3019, 647, 0, 151, 41, 197, 53, 103, 37, 1511, 0, 2267, 3023, 907, 193, 7, 211, 349, 11, 2269, 313, 89, 1297, 227, 1009, 239, 293, 757, 79, 59, 233, 71, 149, 101, 0, 2273, 433, 4547, 107, 379, 827, 4549, 337, 13, 479, 41, 0, 569, 607, 157, 1301, 23, 0, 911, 3037, 67, 701, 31, 1823, 53, 1013, 97, 829, 19, 1303, 4561, 3041, 2281, 73, 13, 0, 163, 179, 83, 397, 761, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 9013 9134).card = 12 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 9013 9134, x) = 108864 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 9013, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 9013) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 108864)
    (l := [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window13 : ∃ i : ℕ, (consecSum i 13).primeFactorsList.length = 13 := by
  have hi : primesIn 1049173 1049388 = ({1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387} : Finset ℕ) := by
    apply interval_certificate 1049173 1049388 _ #[0, 74941, 4663, 419, 0, 13451, 8009, 251, 1063, 524591, 0, 3643, 209837, 524593, 349729, 101, 61717, 853, 29, 131149, 12953, 2311, 967, 87433, 17783, 524599, 233, 61, 0, 757, 12641, 20177, 619, 30859, 1559, 43717, 4051, 439, 116579, 262303, 95383, 7603, 941, 1171, 26903, 27611, 0, 67, 11789, 2663, 2939, 11923, 41969, 5641, 0, 5581, 1597, 1153, 163, 21859, 3581, 4813, 6359, 569, 23, 821, 0, 1543, 6599, 4903, 1877, 12491, 1213, 1289, 38861, 32789, 373, 1399, 149893, 262313, 953, 1867, 209851, 59, 181, 503, 349753, 2281, 167, 174877, 0, 65579, 3331, 524633, 2137, 7949, 80713, 331, 881, 457, 1297, 127, 47, 947, 349759, 229, 13627, 1093, 0, 40357, 137, 262321, 209857, 83, 15661, 4231, 3463, 9539, 61723, 29147, 149899, 521, 5381, 65581, 0, 977, 6949, 1499, 3533, 7187, 4973, 43721, 209861, 22811, 1723, 1187, 14779, 131, 7549, 271, 449, 311, 3557, 87443, 1637, 4643, 3761, 709, 887, 61, 95393, 262331, 823, 1709, 5273, 347, 1061, 104933, 1361, 13807, 0, 1223, 4283, 4523, 116593, 524669, 0, 17489, 5437, 4409, 3209, 4099, 19079, 601, 1523, 262337, 467, 677, 55229, 1901, 1663, 191, 2591, 3407, 359, 174893, 3631, 1009, 349787, 524681, 149909, 283, 7237, 524683, 31799, 131171, 269, 263, 1607, 6101, 8969, 8893, 73, 643, 149911, 47699, 349793, 739, 33851, 19433, 17203, 2677, 69959, 40361, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 1049173 1049388).card = 13 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 1049173 1049388, x) = 13640319 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 1049173, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 1049173) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 13640319)
    (l := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window14 : ∃ i : ℕ, (consecSum i 14).primeFactorsList.length = 14 := by
  have hi : primesIn 73009 73142 = ({73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141} : Finset ℕ) := by
    apply interval_certificate 73009 73142 _ #[0, 149, 24337, 18253, 0, 283, 859, 9127, 61, 3319, 0, 1217, 137, 1259, 241, 163, 127, 4057, 709, 18257, 2213, 109, 10433, 179, 367, 53, 541, 31, 0, 47, 0, 83, 251, 619, 0, 2029, 2087, 36523, 1873, 397, 4297, 487, 229, 2609, 8117, 36527, 769, 761, 1699, 36529, 71, 281, 0, 41, 0, 9133, 4871, 307, 2357, 6089, 821, 7307, 353, 4567, 73, 641, 79, 18269, 24359, 599, 0, 29, 683, 36541, 1433, 151, 311, 937, 197, 571, 2707, 7309, 0, 6091, 3847, 227, 443, 9137, 1091, 131, 5623, 43, 59, 36551, 1783, 1523, 14621, 3323, 8123, 373, 2521, 2437, 647, 37, 24371, 263, 2089, 677, 23, 36559, 24373, 457, 0, 1741, 881, 181, 13, 36563, 0, 277, 337, 103, 1283, 389, 0, 239, 14627, 653, 24379, 97, 109, 53, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 73009 73142).card = 14 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 73009 73142, x) = 1022976 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 73009, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 73009) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 1022976)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window15 : ∃ i : ℕ, (consecSum i 15).primeFactorsList.length = 15 := by
  have hi : primesIn 9742969 9743180 = ({9742969, 9743003, 9743011, 9743017, 9743039, 9743077, 9743081, 9743087, 9743089, 9743119, 9743131, 9743141, 9743161, 9743171, 9743179} : Finset ℕ) := by
    apply interval_certificate 9742969 9743180 _ #[0, 5443, 4783, 7541, 571, 1623829, 499, 739, 360851, 695927, 11059, 12491, 159721, 4871491, 75527, 52951, 331, 49207, 17123, 65831, 191039, 593, 6491, 271, 749461, 907, 683, 2435749, 885727, 1623833, 8539, 9743, 3247667, 4457, 0, 30071, 1948601, 67, 419, 311, 5701, 17093, 0, 2435753, 22093, 971, 1948603, 405959, 0, 66733, 1747, 69593, 673, 883, 573119, 10321, 3511, 587, 1391861, 811919, 197, 3851, 360853, 93683, 27917, 1013, 47527, 3323, 3247679, 58693, 0, 199, 11503, 79861, 2113, 4373, 149893, 22871, 15791, 9157, 5981, 194861, 4999, 2381, 9013, 4871527, 92791, 608941, 33713, 13879, 76717, 787, 3247687, 2687, 885733, 1297, 1948613, 347, 251, 25111, 32369, 4111, 749467, 10499, 48473, 239, 389723, 41, 0, 6871, 31531, 243577, 0, 1623847, 761, 187367, 11, 2269, 0, 202981, 0, 139187, 2617, 2435773, 43691, 541283, 1948619, 2089, 401, 18523, 107, 691, 1759, 3797, 17747, 5437, 102559, 10343, 885737, 143281, 3247703, 503, 198839, 1049, 34673, 941, 649541, 6637, 3347, 21089, 0, 121789, 13043, 9209, 749471, 283, 131, 2437, 12637, 5227, 3023, 3733, 0, 347969, 8707, 4871567, 1948627, 211, 25439, 4871569, 51551, 661, 0, 1619, 512797, 1217893, 911, 695939, 207301, 1123, 179, 194863, 295247, 608947, 3943, 1623859, 45317, 2435789, 1082573, 118819, 19763, 1657, 0, 163, 3061, 547, 20089, 439, 13781, 6619, 4517, 974317, 0, 811931, 647, 1753, 3331, 2311, 7547, 1623863, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 9742969 9743180).card = 15 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 9742969 9743180, x) = 146146275 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 9742969, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 9742969) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 146146275)
    (l := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 11]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window16 : ∃ i : ℕ, (consecSum i 16).primeFactorsList.length = 16 := by
  have hi : primesIn 188017 188282 = ({188017, 188021, 188029, 188107, 188137, 188143, 188147, 188159, 188171, 188179, 188189, 188197, 188249, 188261, 188273, 188281} : Finset ℕ) := by
    apply interval_certificate 188017 188282 _ #[0, 94009, 1607, 79, 0, 31337, 17093, 1237, 109, 2293, 26861, 1741, 0, 18803, 269, 113, 3187, 37, 37607, 1621, 1229, 631, 4373, 1567, 26863, 563, 3299, 887, 263, 337, 4001, 73, 62683, 3761, 1087, 15671, 491, 5531, 199, 2137, 2113, 2411, 1039, 9403, 62687, 101, 3083, 653, 1297, 94033, 139, 47017, 401, 6269, 37, 23509, 20897, 347, 7523, 2239, 6067, 103, 883, 2351, 521, 43, 277, 3617, 12539, 599, 1481, 461, 17099, 2687, 20899, 797, 787, 47, 37619, 2939, 53, 94049, 2381, 19, 1373, 577, 62701, 3359, 2213, 293, 0, 41, 6967, 1447, 349, 3919, 601, 94057, 12541, 359, 8179, 1493, 9901, 4703, 859, 503, 499, 257, 43, 94063, 20903, 5879, 1051, 6271, 449, 6719, 5701, 863, 197, 67, 0, 4951, 31, 409, 4003, 31357, 0, 1069, 113, 151, 0, 15679, 353, 71, 1063, 811, 26879, 10453, 311, 2767, 3301, 94079, 0, 7, 2267, 7237, 101, 47041, 37633, 2851, 26881, 547, 62723, 607, 0, 5227, 11069, 13441, 193, 619, 17107, 397, 0, 97, 103, 2543, 829, 7841, 617, 4091, 421, 47, 0, 41, 613, 5881, 62731, 1289, 283, 15683, 0, 94099, 1901, 941, 467, 4481, 67, 47051, 12547, 677, 11071, 1307, 167, 59, 1459, 223, 1759, 127, 37643, 3361, 6971, 94109, 5087, 3137, 241, 94111, 8963, 173, 7529, 10457, 14479, 47057, 62743, 2689, 4591, 31, 9907, 94117, 89, 47059, 26891, 229, 6491, 181, 3691, 94121, 157, 83, 37649, 1543, 479, 23531, 0, 251, 26893, 2477, 1609, 199, 1637, 53, 2383, 113, 62753, 9413, 0, 10459, 6073, 233, 163, 557, 2579, 541, 3191, 281, 367, 41, 0, 31379, 443, 389, 647, 4093, 2069, 523, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 188017 188282).card = 16 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 188017 188282, x) = 3010560 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 188017, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 188017) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 3010560)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window17 : ∃ i : ℕ, (consecSum i 17).primeFactorsList.length = 17 := by
  have hi : primesIn 382355863 382356434 = ({382355863, 382355929, 382356011, 382356031, 382356067, 382356083, 382356131, 382356137, 382356173, 382356211, 382356239, 382356241, 382356251, 382356253, 382356391, 382356427, 382356433} : Finset ℕ) := by
    apply interval_certificate 382355863 382356434 _ #[0, 188911, 292993, 8311, 29123, 4363, 127921, 2941199, 2963999, 202519, 9325753, 17599, 571, 13655567, 3863, 191177939, 4943, 8191, 149533, 191177941, 17291, 95588971, 76471177, 523, 38393, 5813, 127451963, 17231, 19609, 134443, 24499, 6592343, 25490393, 50363, 4965661, 63725983, 1586539, 3823559, 59921, 1801, 18731, 6053, 8807, 476753, 127451969, 511171, 2262461, 2677, 19841, 32939, 415153, 108439, 76471183, 202949, 1304969, 28069, 3862181, 4779449, 1940893, 158129, 46589, 6113, 42841, 1499, 54881, 143527, 0, 56983, 2160203, 13655569, 6947, 767783, 87797, 28517, 6779, 191177969, 2099, 59557, 34759631, 11245763, 6707999, 47794493, 1077059, 18617, 494639, 7352999, 127451983, 44203, 13859, 24971, 503, 4007, 207239, 4156043, 8891999, 1483, 3547, 1365557, 9803999, 10831, 34759633, 1180111, 2066789, 191177983, 13477, 937, 5237753, 12745199, 4839949, 95588993, 57179, 577, 58153, 937147, 5779, 191177989, 43633, 19117799, 99133, 206233, 74869, 4259, 2447, 155303, 29411999, 34747, 953, 648061, 232153, 1619, 125651, 11261, 10924457, 211949, 56171, 4067617, 204797, 43, 147457, 479, 1261901, 95589001, 14143, 63726001, 3821, 47794501, 40193, 77557, 0, 31863001, 147799, 520921, 9239, 6869, 4606699, 643697, 120503, 10487, 109589, 47123, 244943, 349, 664967, 14706001, 2499059, 124303, 149183, 1820743, 0, 5974313, 556559, 191178017, 76471207, 10621001, 1332251, 529579, 9137, 6343, 26119, 872959, 8892001, 803269, 379, 6167033, 8291, 346337, 13997, 96799, 2909, 809, 346651, 100673, 788363, 47794507, 48259, 27311147, 348547, 9413, 22491533, 64609, 42484007, 7211, 120049, 563947, 0, 12163, 1902269, 29663, 16624177, 252881, 221399, 191178037, 5098081, 599, 12334067, 541, 71777, 6073, 169259, 191178041, 0, 2896637, 742439, 5827, 1795099, 33493, 276869, 4248401, 25117, 3163, 9721, 6389, 21523, 995719, 13184693, 3607133, 8219, 6581, 267569, 63726017, 271367, 409, 81439, 136849, 19501, 5807, 2345743, 38235611, 192817, 1405721, 169409, 68449, 1047551, 5563, 12917, 970447, 277, 3881, 54622303, 191178061, 736717, 95589031, 3058849, 9043, 28447, 14107, 2207, 2941201, 0, 31863011, 20124007, 309851, 1213829, 713351, 0, 226783, 23857, 3449, 127452047, 27311153, 29412011, 2655251, 76471229, 11245769, 127452049, 95589037, 54622307, 6263, 23197, 25933, 14161339, 1786711, 2636939, 1039, 42451, 3557, 127452053, 193, 20483, 11317, 2851, 95589041, 140831, 414703, 6480613, 15931507, 56453, 176201, 2236001, 1129, 0, 1044689, 15294247, 23897261, 383, 191178089, 3383683, 41651, 1065059, 14706007, 139597, 235441, 76471237, 353, 10333951, 12713, 42484021, 2012401, 54622313, 3982877, 4296137, 17379827, 17989, 687691, 22491541, 3034573, 525937, 3181, 673, 191178101, 2663, 601189, 9833, 675541, 14891, 23269, 874957, 43499, 0, 9803, 4394899, 12823, 9311, 482773, 229093, 191178109, 35771, 62273, 29412017, 63726037, 143797, 1091, 1699361, 462901, 5209, 1677001, 4133, 243539, 7497181, 67033, 9151, 544667, 1253627, 95589059, 80513, 66083, 0, 227593, 0, 160789, 42484027, 136361, 76471249, 285767, 17011, 165379, 10859, 467, 0, 10621007, 0, 27311161, 2221, 16301, 7214269, 3733, 89273, 133691, 107, 3583, 51607, 10141, 21319, 121229, 127452089, 7229, 2239, 63409, 1198609, 146609, 9804007, 156319, 2184893, 31863023, 851573, 8312093, 24859, 203381, 106417, 547, 9325763, 95589071, 22739, 14706011, 4839953, 73757, 54622327, 38235629, 1721, 845921, 34759663, 2055679, 76471259, 647, 42484033, 8429, 1730119, 619, 386609, 191178151, 80209, 1049, 231031, 210317, 953507, 24809, 127452103, 14723, 2532161, 1225501, 375227, 2137, 1307, 5622887, 54622331, 63726053, 644783, 5519, 47717, 191178161, 8761, 1609, 37951, 17379833, 2711747, 10567, 13184701, 5449, 203057, 1021, 2499061, 2618879, 14869, 7965757, 518801, 2100859, 470303, 19117817, 66601, 372667, 605953, 18839, 3641489, 10889, 16624189, 2896639, 4606703, 3019, 18257, 426737, 11863, 76871, 182509, 3083519, 2089379, 6592351, 709381, 8363, 7643, 859, 2404757, 7353007, 1553, 115237, 22491551, 223339, 1573483, 1249, 60509, 861163, 156511, 4067621, 1019617, 185971, 43063, 6899, 26699, 143743, 367, 60943, 919, 234287, 76471277, 70003, 157, 95589097, 235007, 980401, 0, 4344959, 5541397, 265157, 76471279, 12781, 448249, 191178199, 353053, 955891, 7253, 11443, 45319, 1426703, 75193, 24413, 51859, 325133, 19759, 90821, 640463, 95589103, 5323, 1931093, 10924469, 53, 127452139, 313, 1360699, 3089, 8135243, 27311173, 7127, 126107, 1390387, 63726071, 0, 26501, 1579, 1811, 19073, 31991, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 382355863 382356434).card = 17 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 382355863 382356434, x) = 6500054871 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 382355863, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 382355863) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 6500054871)
    (l := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 151]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window18 : ∃ i : ℕ, (consecSum i 18).primeFactorsList.length = 18 := by
  have hi : primesIn 236527 236750 = ({236527, 236549, 236563, 236573, 236609, 236627, 236641, 236653, 236659, 236681, 236699, 236701, 236707, 236713, 236723, 236729, 236737, 236749} : Finset ℕ) := by
    apply interval_certificate 236527 236750 _ #[0, 14783, 641, 109, 211, 857, 21503, 521, 1213, 29567, 33791, 773, 4463, 11827, 2131, 1171, 5501, 11, 47309, 118273, 8761, 4549, 0, 83, 719, 29569, 2719, 118277, 23, 6571, 1033, 277, 78853, 2957, 587, 443, 0, 59141, 751, 10753, 1307, 9857, 12451, 577, 78857, 71, 0, 337, 9463, 7393, 107, 139, 33797, 3943, 659, 4079, 271, 29573, 47317, 131, 18199, 283, 4639, 401, 2297, 53, 463, 118297, 15773, 59149, 1201, 839, 157, 13, 127, 421, 1061, 19717, 599, 6959, 593, 3697, 0, 239, 199, 397, 6067, 16901, 1279, 9859, 1567, 613, 431, 11831, 439, 349, 449, 643, 631, 479, 0, 313, 5503, 23663, 78877, 2689, 2851, 39439, 6761, 59159, 26293, 661, 167, 29, 0, 16903, 101, 883, 53, 13147, 10289, 29581, 191, 4733, 2659, 41, 0, 347, 1753, 2113, 13921, 39443, 0, 11833, 78887, 491, 33809, 173, 331, 1621, 78889, 59167, 8161, 23, 761, 43, 26297, 6961, 9467, 163, 33811, 9103, 78893, 97, 0, 487, 12457, 107, 509, 118343, 21517, 4931, 6397, 23669, 17, 1259, 251, 383, 47339, 29587, 307, 53, 0, 263, 0, 6229, 78901, 569, 6763, 39451, 0, 59, 797, 23671, 3533, 1409, 0, 1667, 367, 83, 139, 13151, 4831, 269, 4153, 118361, 0, 19727, 557, 457, 907, 233, 0, 607, 21521, 59183, 11273, 2887, 419, 137, 0, 118369, 73, 89, 3881, 211, 18211, 293, 5261, 118373, 1091, 181, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 236527 236750).card = 18 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 236527 236750, x) = 4259840 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 236527, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 236527) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 4259840)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 13]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window19 : ∃ i : ℕ, (consecSum i 19).primeFactorsList.length = 19 := by
  have hi : primesIn 3198295691 3198296052 = ({3198295691, 3198295693, 3198295717, 3198295729, 3198295739, 3198295787, 3198295801, 3198295811, 3198295829, 3198295831, 3198295847, 3198295871, 3198295907, 3198295909, 3198295927, 3198295937, 3198296029, 3198296039, 3198296051} : Finset ℕ) := by
    apply interval_certificate 3198295691 3198296052 _ #[0, 240763, 0, 1439377, 30459959, 199893481, 6869, 2351, 331739, 31982957, 2712719, 2333, 13726591, 202219, 8629, 30172601, 56110451, 799573927, 65271341, 11321, 12421, 99946741, 1066098571, 374771, 13609769, 751, 0, 27104201, 2063, 79957393, 1202819, 533049287, 5133701, 778553, 3041, 744829, 290754157, 6481, 0, 1473869, 62711681, 213847, 167039, 533049289, 639659147, 399786967, 317, 524827, 0, 1838101, 719203, 3798451, 1066098581, 4663, 17203, 809, 5269021, 47033761, 1365043, 984091, 4933, 133262323, 324799, 136481, 71073239, 20731, 3622079, 1283, 33769, 9343, 17627, 4621, 41411, 24481, 5375287, 1599147883, 9780721, 399786971, 110286061, 106609859, 290754161, 1376203, 4297, 1695809, 386501, 2562737, 54208403, 415687, 152299799, 159914789, 4989541, 950177, 2305909, 1132541, 146141, 50891, 0, 1352917, 43291, 134213, 355366199, 3691, 41536309, 700459, 2687, 18594743, 46352113, 11279, 5084731, 401, 0, 7537, 13494919, 215693, 5011, 14741, 377291, 20857, 7560983, 389561, 0, 56503, 410617, 228449701, 887, 23516881, 87887, 494939, 52431079, 97927, 7307, 1599147911, 205111, 398989, 933809, 32443, 26017, 8786527, 0, 106609861, 0, 3257, 324931, 16486061, 198221, 40697, 2402927, 1599147919, 219407, 2441, 246022757, 29851, 612583, 31259, 71073241, 1599147923, 0, 117619, 1911713, 3762701, 1066098617, 799573963, 47735759, 48989, 3079, 73, 70823, 121267, 15302851, 53304931, 19621447, 1599147931, 50766601, 3147929, 12069041, 23176057, 56311, 1821353, 525949, 2969, 0, 10151, 86440429, 1599147937, 8528789, 7335541, 8837, 10009, 1568561, 100829, 16001, 2111, 17670143, 2239703, 711523, 4175321, 1066098629, 199893493, 139056343, 35536621, 2617, 72688543, 29531, 1599147947, 10841681, 1319429, 29537, 13003, 355366211, 8161, 4153, 533049317, 6186259, 99946747, 4351423, 123011381, 0, 29613851, 0, 4931, 1066098637, 1009, 453209, 5443, 1089709, 4831, 3163, 1774859, 35146109, 198899, 145133, 1613671, 4053607, 799573981, 1511, 25383301, 0, 14767, 14604091, 1597, 67153, 121313, 953861, 1599147967, 1063, 9749, 0, 156641, 218657, 6529, 17477027, 1599147971, 49169, 165133, 49204553, 100003, 12071, 292777, 40169, 453659, 31051417, 6121, 355366217, 4159, 3349001, 13229, 2931527, 44201, 1066098653, 214363, 29063, 6089, 24414473, 378407, 849481, 303271, 317701, 733, 20681, 319829597, 515771, 27571517, 15391, 5441, 18275977, 399786997, 96401, 51585419, 78007219, 9337, 139056347, 997597, 1170251, 2647, 29789, 4283, 14461, 799573997, 16922201, 1931, 13709, 7013807, 64237, 105967, 213219733, 114224857, 51827, 1051, 586951, 399787, 100169, 32647, 4967, 11588029, 639659201, 1599148003, 355366223, 647953, 103170839, 3767, 18553, 799574003, 1642679, 589439, 2309239, 822607, 456899431, 136691, 9963539, 229433, 1041451, 533049337, 246022771, 601, 14214649, 55609, 139056349, 7873, 0, 1031, 152299811, 24043, 45046423, 177683113, 58150837, 442487, 62711687, 13687, 0, 10883, 6567343, 1599148021, 118455409, 32653, 211039, 48459031, 2863291, 7949, 7559, 4259, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 3198295691 3198296052).card = 19 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 3198295691 3198296052, x) = 60767621145 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 3198295691, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 3198295691) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 60767621145)
    (l := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 11, 11]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem window20 : ∃ i : ℕ, (consecSum i 20).primeFactorsList.length = 20 := by
  have hi : primesIn 1843111 1843322 = ({1843111, 1843117, 1843129, 1843139, 1843141, 1843147, 1843159, 1843169, 1843183, 1843189, 1843201, 1843207, 1843213, 1843217, 1843241, 1843253, 1843273, 1843277, 1843313, 1843321} : Finset ℕ) := by
    apply interval_certificate 1843111 1843322 _ #[0, 230389, 1103, 41, 6043, 13963, 0, 24907, 204791, 23039, 263303, 307187, 599, 15889, 983, 921563, 12889, 53, 0, 1237, 614377, 2339, 97007, 307189, 7523, 929, 204793, 421, 0, 139, 0, 761, 5437, 230393, 821, 102397, 0, 460787, 101, 193, 631, 47, 4889, 1171, 41, 65827, 108421, 1109, 0, 71, 614387, 921581, 1471, 51199, 368633, 70891, 19819, 241, 0, 131, 8819, 460793, 204797, 2357, 73727, 1259, 3607, 921589, 283, 587, 419, 107, 0, 2351, 1193, 1039, 3407, 571, 0, 109, 1721, 479, 15233, 3167, 8573, 11239, 26713, 137, 39217, 5, 0, 921601, 1327, 257, 4051, 307201, 0, 13553, 3593, 184321, 63559, 21943, 0, 1877, 11171, 115201, 0, 7877, 4463, 4007, 2683, 921611, 2797, 76801, 4337, 11969, 204803, 307, 1607, 61441, 1997, 57601, 12539, 17389, 368647, 5689, 67, 21433, 614413, 227, 0, 1063, 80141, 35447, 40961, 19609, 13859, 3491, 3947, 101, 614417, 460813, 0, 14629, 368651, 2039, 313, 921629, 9857, 991, 263323, 1637, 293, 347, 368653, 37, 3067, 65831, 21187, 1289, 4643, 25601, 0, 921637, 3511, 27107, 0, 127, 149, 23041, 433, 2687, 839, 153607, 19403, 921643, 11593, 2237, 107, 6827, 613, 41893, 769, 921647, 757, 211, 5927, 521, 1879, 18433, 14071, 4327, 647, 181, 122887, 1847, 23333, 51203, 141793, 1549, 614437, 5009, 0, 2539, 2131, 460829, 3251, 4133, 44959, 15361, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 1843111 1843322).card = 20 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 1843111 1843322, x) = 36864000 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 1843111, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 1843111) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 36864000)
    (l := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

/-- A formal extension beyond the registered finite range: every length 9 through 20. -/
theorem nine_through_twenty : ∀ n : ℕ, 8 < n → n ≤ 20 →
    ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n := by
  intro n hn h20
  interval_cases n
  · exact window9
  · exact window10
  · exact window11
  · exact window12
  · exact window13
  · exact window14
  · exact window15
  · exact window16
  · exact window17
  · exact window18
  · exact window19
  · exact window20

theorem window3 : ∃ i : ℕ, (consecSum i 3).primeFactorsList.length = 3 := by
  have hi : primesIn 137 150 = ({137, 139, 149} : Finset ℕ) := by
    apply interval_certificate 137 150 _ #[0, 23, 0, 7, 47, 71, 13, 3, 29, 73, 7, 37, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 137 150).card = 3 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 137 150, x) = 425 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 137, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 137) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 425)
    (l := [5, 5, 17]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

theorem window4 : ∃ i : ℕ, (consecSum i 4).primeFactorsList.length = 4 := by
  have hi : primesIn 5 14 = ({5, 7, 11, 13} : Finset ℕ) := by
    apply interval_certificate 5 14 _ #[0, 3, 0, 2, 3, 5, 0, 3, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 5 14).card = 4 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 5 14, x) = 36 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 5, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 5) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 36)
    (l := [2, 2, 3, 3]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

theorem window5 : ∃ i : ℕ, (consecSum i 5).primeFactorsList.length = 5 := by
  have hi : primesIn 41 60 = ({41, 43, 47, 53, 59} : Finset ℕ) := by
    apply interval_certificate 41 60 _ #[0, 7, 0, 11, 5, 23, 0, 3, 7, 5, 17, 13, 0, 3, 11, 7, 19, 29, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 41 60).card = 5 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 41 60, x) = 243 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 41, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 41) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 243)
    (l := [3, 3, 3, 3, 3]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

theorem window6 : ∃ i : ℕ, (consecSum i 6).primeFactorsList.length = 6 := by
  have hi : primesIn 109 140 = ({109, 113, 127, 131, 137, 139} : Finset ℕ) := by
    apply interval_certificate 109 140 _ #[0, 11, 37, 7, 0, 19, 23, 29, 13, 59, 17, 5, 11, 61, 41, 31, 5, 7, 0, 2, 43, 13, 0, 11, 19, 67, 5, 17, 0, 23, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 109 140).card = 6 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 109 140, x) = 756 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 109, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 109) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 756)
    (l := [2, 2, 3, 3, 3, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

theorem window7 : ∃ i : ℕ, (consecSum i 7).primeFactorsList.length = 7 := by
  have hi : primesIn 4253 4290 = ({4253, 4259, 4261, 4271, 4273, 4283, 4289} : Finset ℕ) := by
    apply interval_certificate 4253 4290 _ #[0, 709, 37, 19, 43, 2129, 0, 71, 0, 2131, 29, 41, 853, 79, 251, 97, 1423, 61, 0, 89, 0, 2137, 19, 1069, 47, 31, 389, 107, 1427, 2141, 0, 17, 857, 2143, 1429, 67, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 4253 4290).card = 7 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 4253 4290, x) = 29889 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 4253, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 4253) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 29889)
    (l := [3, 3, 3, 3, 3, 3, 41]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

theorem window8 : ∃ i : ℕ, (consecSum i 8).primeFactorsList.length = 8 := by
  have hi : primesIn 569 608 = ({569, 571, 577, 587, 593, 599, 601, 607} : Finset ℕ) := by
    apply interval_certificate 569 608 _ #[0, 19, 0, 13, 191, 41, 23, 3, 0, 17, 193, 29, 83, 97, 53, 73, 13, 293, 0, 7, 31, 59, 197, 37, 0, 11, 17, 149, 199, 23, 0, 5, 0, 43, 67, 151, 11, 101, 0]
    · intro p hp
      fin_cases hp <;> norm_num
    · decide +kernel
    · decide +kernel
  have hn : (primesIn 569 608).card = 8 := by rw [hi]; decide +kernel
  have hsum : (∑ x ∈ primesIn 569 608, x) = 4704 := by rw [hi]; decide +kernel
  refine ⟨Nat.count Nat.Prime 569, ?_⟩
  rw [sum_consecutive (by norm_num : Nat.Prime 569) (by decide) hn, hsum]
  have hfac := Nat.primeFactorsList_unique (n := 4704)
    (l := [2, 2, 2, 2, 2, 3, 7, 7]) (by norm_num) (by decide)
  exact hfac.length_eq.symm

/-- The conjectured existence statement for every length from 3 through 20. -/
theorem three_through_twenty : ∀ n : ℕ, 2 < n → n ≤ 20 →
    ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n := by
  intro n hn h20
  by_cases h8 : 8 < n
  · exact nine_through_twenty n h8 h20
  have hn8 : n ≤ 8 := by omega
  interval_cases n
  · exact window3
  · exact window4
  · exact window5
  · exact window6
  · exact window7
  · exact window8

end A339185Windows

theorem OMA.solution : OMA.R_oeis_a339185_R1_H1_R1.H2 := by
  intro n hn h14
  exact A339185Windows.nine_through_twenty n hn (by omega)
