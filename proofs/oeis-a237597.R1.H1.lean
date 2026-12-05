import OMAReductions.R_oeis_a237597_R1

namespace OMA
open OMA.R_oeis_a237597_R1

private abbrev Ev := ℕ × Bool × ℕ

private def P53 : ℕ := 1086305282573001491
private def P2503 : ℕ := 663111192996039904291464035484342186059111471281815277939326580573709077454778520054407125095496364792402709455673976295327433451559888294797469848660788628252335404019222102921931388478163829167910182528346715987233606790503484599271100838415469739059517093350515906081383174190826986065529710895038278160287824575079593889312466630596822073737584233762264070034164395611026210027998855739455057818293505395584549483141207258530067078626993213099283568798851261827277561845814135993916726598212998779158626421004091446045047091191670651701529945064087227788731392923829056894099463856171535077037867488527360654140649334610685682073359915639146394276362200495294673039233018206129850682266353427174575469161822125583187957283676070171246843206581016361355397601073259637398625119319775763465686898808740508941316376621239310080716323617250349830888535569059939327451281186815486941716235593243308059708571910612689702267838578709123595472570986919574879937182253850196639192558191641363926586518016845852873185201432877834888609353890600852240088899591592137

set_option maxRecDepth 4000 in
private def primes7_2503 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503]

private def isP53 (x : ℕ) : Bool :=
  decide (x = 2 ∨ x = 3 ∨ x = 5) ||
  (decide (7 ≤ x) && decide (Nat.gcd x 30 = 1) &&
    (decide (x ≤ 53) && decide (P53 % x = 0) || decide (53 < x) && decide (Nat.gcd x P53 = 1)))

private theorem P53_eq_prod :
    P53 = ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).prod := rfl

private theorem P53_prime_factors_le {p : ℕ} (hp : p.Prime) (hd : p ∣ P53) : p ≤ 53 := by
  rw [P53_eq_prod] at hd
  have hmem : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≤ 53) → p ∣ L.prod → p ≤ 53 := by
    intro L hL hdiv
    induction L with
    | nil => simp at hdiv; exact absurd hdiv hp.ne_one
    | cons a t ih =>
      simp only [List.prod_cons] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | ht
      · have hpa := hL a List.mem_cons_self
        rw [(Nat.prime_dvd_prime_iff_eq hp hpa.1).mp ha]
        exact hpa.2
      · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ht
  exact hmem _ (by decide) hd

private theorem P53_dvd {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h53 : p ≤ 53) : p ∣ P53 := by
  have hall : (List.range 54).all (fun x =>
      decide (x < 7 ∨ P53 % x = 0 ∨ x % 2 = 0 ∨ x % 3 = 0 ∨ x % 5 = 0 ∨ x = 49)) = true := by decide
  have hx := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hx
  rcases hx with hlt | hd | h2 | h3 | h5 | h49
  · omega
  · exact Nat.dvd_of_mod_eq_zero hd
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h5); omega
  · subst h49; exact absurd hp (by decide)

private theorem isP53_iff {x : ℕ} (hx : x ≤ 2520) : isP53 x = true ↔ x.Prime := by
  unfold isP53
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hsmall | ⟨⟨h7, h30⟩, ⟨hle53, hdvd⟩ | ⟨hgt53, hgcd⟩⟩)
    · rcases hsmall with rfl | rfl | rfl <;> decide
    · have hall : (List.range 54).all (fun y =>
          decide (y < 7 ∨ Nat.gcd y 30 ≠ 1 ∨ P53 % y ≠ 0 ∨
            y ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ))) = true := by decide
      have hy := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at hy
      rcases hy with h1 | h2 | h3 | hmem
      · omega
      · exact absurd h30 h2
      · exact absurd hdvd h3
      · revert hmem; generalize x = y; revert y; decide
    · by_contra hnp
      have hm_pr : x.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
      have hm_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
      have hm_le : x.minFac ≤ 53 := by nlinarith
      have hm_ge7 : 7 ≤ x.minFac := by
        have h2 := hm_pr.two_le
        have hn2 : x.minFac ≠ 2 := by
          intro h
          have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
          rw [h30] at this; exact hm_pr.not_dvd_one this
        have hn3 : x.minFac ≠ 3 := by
          intro h
          have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
          rw [h30] at this; exact hm_pr.not_dvd_one this
        have hn5 : x.minFac ≠ 5 := by
          intro h
          have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
          rw [h30] at this; exact hm_pr.not_dvd_one this
        have hn4 : x.minFac ≠ 4 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
        have hn6 : x.minFac ≠ 6 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
        omega
      have hd53 : x.minFac ∣ P53 := P53_dvd hm_pr hm_ge7 hm_le
      have hdg : x.minFac ∣ Nat.gcd x P53 := Nat.dvd_gcd hm_dvd hd53
      rw [hgcd] at hdg
      exact hm_pr.not_dvd_one hdg
  · intro hpr
    by_cases hsmall : x = 2 ∨ x = 3 ∨ x = 5
    · exact Or.inl hsmall
    · right
      have h7 : 7 ≤ x := by
        have h2 := hpr.two_le
        have hn4 : x ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        have hn6 : x ≠ 6 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        omega
      have h30 : Nat.gcd x 30 = 1 := by
        rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hpr]
        intro hd
        have : x ≤ 30 := Nat.le_of_dvd (by omega) hd
        have hall : (List.range 31).all (fun y => decide (y < 7 ∨ 30 % y ≠ 0 ∨ y % 2 = 0 ∨ y % 3 = 0 ∨ y % 5 = 0)) = true := by decide
        have hy := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq] at hy
        rcases hy with h1 | h2 | h2' | h3' | h5'
        · omega
        · exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Nat.dvd_of_mod_eq_zero h2'); omega
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h3'); omega
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hpr).mp (Nat.dvd_of_mod_eq_zero h5'); omega
      refine ⟨⟨h7, h30⟩, ?_⟩
      by_cases hle53 : x ≤ 53
      · left; exact ⟨hle53, Nat.mod_eq_zero_of_dvd (P53_dvd hpr h7 hle53)⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hpr]
        intro hd
        have := P53_prime_factors_le hpr hd
        omega

set_option maxRecDepth 4000 in
private theorem P2503_eq_prod : P2503 = primes7_2503.prod := rfl

set_option maxRecDepth 8000 in
private theorem primes7_2503_all_ok :
    primes7_2503.all (fun p => decide (7 ≤ p ∧ p ≤ 2503) && isP53 p) = true := by decide

set_option maxRecDepth 8000 in
private theorem primes7_2503_complete_ok :
    (List.range 2504).all (fun p => decide (p < 7) || !(isP53 p) || primes7_2503.contains p) = true := by decide

private theorem P2503_prime_factors_le {p : ℕ} (hp : p.Prime) (hd : p ∣ P2503) : p ≤ 2503 := by
  rw [P2503_eq_prod] at hd
  have hall : ∀ q ∈ primes7_2503, q.Prime ∧ q ≤ 2503 := by
    intro q hq
    have h := List.all_eq_true.mp primes7_2503_all_ok q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(isP53_iff (by omega)).mp h.2, h.1.2⟩
  have hmem : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≤ 2503) → p ∣ L.prod → p ≤ 2503 := by
    intro L hL hdiv
    induction L with
    | nil => simp at hdiv; exact absurd hdiv hp.ne_one
    | cons a t ih =>
      simp only [List.prod_cons] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | ht
      · have hpa := hL a List.mem_cons_self
        rw [(Nat.prime_dvd_prime_iff_eq hp hpa.1).mp ha]
        exact hpa.2
      · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ht
  exact hmem primes7_2503 hall hd

private theorem P2503_dvd {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hle : p ≤ 2503) : p ∣ P2503 := by
  have h := List.all_eq_true.mp primes7_2503_complete_ok p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with (h1 | h2) | hmem
  · omega
  · have htr := (isP53_iff (by omega)).mpr hp
    rw [htr] at h2; cases h2
  · rw [P2503_eq_prod]
    exact List.dvd_prod (List.contains_iff_mem.mp hmem)

private theorem isP_iff {x : ℕ} (hlo : 2503 < x) (hhi : x ≤ 6270000) (h30 : Nat.gcd x 30 = 1) :
    Nat.gcd x P2503 = 1 ↔ x.Prime := by
  constructor
  · intro hgcd
    by_contra hnp
    have hm_pr : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
    have hm_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : x.minFac ≤ 2503 := by nlinarith
    have hm_ge7 : 7 ≤ x.minFac := by
      have h2 := hm_pr.two_le
      have hn2 : x.minFac ≠ 2 := by
        intro h
        have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
        rw [h30] at this; exact hm_pr.not_dvd_one this
      have hn3 : x.minFac ≠ 3 := by
        intro h
        have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
        rw [h30] at this; exact hm_pr.not_dvd_one this
      have hn5 : x.minFac ≠ 5 := by
        intro h
        have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
        rw [h30] at this; exact hm_pr.not_dvd_one this
      have hn4 : x.minFac ≠ 4 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
      have hn6 : x.minFac ≠ 6 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
      omega
    have hd : x.minFac ∣ P2503 := P2503_dvd hm_pr hm_ge7 hm_le
    have hdg : x.minFac ∣ Nat.gcd x P2503 := Nat.dvd_gcd hm_dvd hd
    rw [hgcd] at hdg
    exact hm_pr.not_dvd_one hdg
  · intro hpr
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hpr]
    intro hd
    have := P2503_prime_factors_le hpr hd
    omega

private def isP (n : ℕ) : ℕ :=
  if Nat.gcd n P2503 == 1 then 1 else 0

private def isPFull (n : ℕ) : ℕ :=
  if n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n P2503 == 1 then 1 else 0

private theorem gcd30_of_mods {x : ℕ} (h2 : x % 2 ≠ 0) (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) :
    Nat.gcd x 30 = 1 := by
  have h : x % 30 < 30 := Nat.mod_lt x (by omega)
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  have hm2 : (x % 30) % 2 ≠ 0 := by omega
  have hm3 : (x % 30) % 3 ≠ 0 := by omega
  have hm5 : (x % 30) % 5 ≠ 0 := by omega
  revert h hm2 hm3 hm5
  generalize x % 30 = r
  intro h hm2 hm3 hm5
  interval_cases r <;> simp_all

private theorem isPFull_eq {x : ℕ} (hlo : 2503 < x) (hhi : x ≤ 6270000) :
    isPFull x = if x.Prime then 1 else 0 := by
  unfold isPFull
  by_cases h2 : x % 2 = 0
  · have hnp : ¬ x.Prime := fun hp => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2); omega
    simp [h2, hnp]
  · by_cases h3 : x % 3 = 0
    · have hnp : ¬ x.Prime := fun hp => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3); omega
      simp [h3, hnp]
    · by_cases h5 : x % 5 = 0
      · have hnp : ¬ x.Prime := fun hp => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h5); omega
        simp [h5, hnp]
      · have h30 := gcd30_of_mods h2 h3 h5
        have hiff := isP_iff hlo hhi h30
        have hb2 : (x % 2 != 0) = true := bne_iff_ne.mpr h2
        have hb3 : (x % 3 != 0) = true := bne_iff_ne.mpr h3
        have hb5 : (x % 5 != 0) = true := bne_iff_ne.mpr h5
        rw [hb2, hb3, hb5]
        by_cases hg : Nat.gcd x P2503 = 1
        · simp [hg, hiff.mp hg]
        · have hnp : ¬ x.Prime := fun hp => hg (hiff.mpr hp)
          simp [hg, hnp]

private theorem isP_eq_of_gcd30 {x : ℕ} (hlo : 2503 < x) (hhi : x ≤ 6270000) (h30 : Nat.gcd x 30 = 1) :
    isP x = if x.Prime then 1 else 0 := by
  unfold isP
  have hiff := isP_iff hlo hhi h30
  by_cases hg : Nat.gcd x P2503 = 1
  · simp [hg, hiff.mp hg]
  · have hnp : ¬ x.Prime := fun hp => hg (hiff.mpr hp)
    simp [hg, hnp]

private theorem not_prime_of_mod {x d : ℕ} (hd : d.Prime) (hgt : d < x) (hm : x % d = 0) :
    ¬ x.Prime := fun hp => by
  have := (Nat.prime_dvd_prime_iff_eq hd hp).mp (Nat.dvd_of_mod_eq_zero hm)
  omega

private def block30 (b : ℕ) : ℕ :=
  isP (b + 1) + isP (b + 7) + isP (b + 11) + isP (b + 13) +
  isP (b + 17) + isP (b + 19) + isP (b + 23) + isP (b + 29)

private def countTree : ℕ → ℕ → ℕ
  | 0, b => block30 b
  | d + 1, b => countTree d b + countTree d (b + 30 * (1 <<< d))

private theorem primeCounting'_succ (m : ℕ) :
    Nat.primeCounting' (m + 1) = Nat.primeCounting' m + if m.Prime then 1 else 0 := by
  simp only [Nat.primeCounting', Nat.count_succ]

private theorem block30_eq {b : ℕ} (h30 : 30 ∣ b) (hlo : 2503 < b) (hhi : b + 30 ≤ 6270000) :
    Nat.primeCounting' (b + 30) = Nat.primeCounting' b + block30 b := by
  obtain ⟨q, rfl⟩ := h30
  have step_np : ∀ r : ℕ, (r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0) → r < 30 →
      ¬ (30 * q + r).Prime := by
    intro r hr _
    rcases hr with h2 | h3 | h5
    · exact not_prime_of_mod Nat.prime_two (by omega) (by omega)
    · exact not_prime_of_mod Nat.prime_three (by omega) (by omega)
    · exact not_prime_of_mod Nat.prime_five (by omega) (by omega)
  have step_p : ∀ r : ℕ, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r < 30 →
      (if (30 * q + r).Prime then 1 else 0) = isP (30 * q + r) := by
    intro r h2 h3 h5 hr
    exact (isP_eq_of_gcd30 (by omega) (by omega) (gcd30_of_mods (by omega) (by omega) (by omega))).symm
  unfold block30
  have h1 := step_p 1 (by decide) (by decide) (by decide) (by decide)
  have h7 := step_p 7 (by decide) (by decide) (by decide) (by decide)
  have h11 := step_p 11 (by decide) (by decide) (by decide) (by decide)
  have h13 := step_p 13 (by decide) (by decide) (by decide) (by decide)
  have h17 := step_p 17 (by decide) (by decide) (by decide) (by decide)
  have h19 := step_p 19 (by decide) (by decide) (by decide) (by decide)
  have h23 := step_p 23 (by decide) (by decide) (by decide) (by decide)
  have h29 := step_p 29 (by decide) (by decide) (by decide) (by decide)
  have np0 : ¬ (30 * q).Prime := by simpa using step_np 0 (by decide) (by decide)
  have np2 := step_np 2 (by decide) (by decide)
  have np3 := step_np 3 (by decide) (by decide)
  have np4 := step_np 4 (by decide) (by decide)
  have np5 := step_np 5 (by decide) (by decide)
  have np6 := step_np 6 (by decide) (by decide)
  have np8 := step_np 8 (by decide) (by decide)
  have np9 := step_np 9 (by decide) (by decide)
  have np10 := step_np 10 (by decide) (by decide)
  have np12 := step_np 12 (by decide) (by decide)
  have np14 := step_np 14 (by decide) (by decide)
  have np15 := step_np 15 (by decide) (by decide)
  have np16 := step_np 16 (by decide) (by decide)
  have np18 := step_np 18 (by decide) (by decide)
  have np20 := step_np 20 (by decide) (by decide)
  have np21 := step_np 21 (by decide) (by decide)
  have np22 := step_np 22 (by decide) (by decide)
  have np24 := step_np 24 (by decide) (by decide)
  have np25 := step_np 25 (by decide) (by decide)
  have np26 := step_np 26 (by decide) (by decide)
  have np27 := step_np 27 (by decide) (by decide)
  have np28 := step_np 28 (by decide) (by decide)
  have hu29 : Nat.primeCounting' (30 * q + 30) = Nat.primeCounting' (30 * q + 29) + isP (30 * q + 29) := by rw [show 30 * q + 30 = (30 * q + 29) + 1 from rfl, primeCounting'_succ, h29]
  have hu28 : Nat.primeCounting' (30 * q + 29) = Nat.primeCounting' (30 * q + 28) + 0 := by rw [show 30 * q + 29 = (30 * q + 28) + 1 from rfl, primeCounting'_succ, if_neg np28]
  have hu27 : Nat.primeCounting' (30 * q + 28) = Nat.primeCounting' (30 * q + 27) + 0 := by rw [show 30 * q + 28 = (30 * q + 27) + 1 from rfl, primeCounting'_succ, if_neg np27]
  have hu26 : Nat.primeCounting' (30 * q + 27) = Nat.primeCounting' (30 * q + 26) + 0 := by rw [show 30 * q + 27 = (30 * q + 26) + 1 from rfl, primeCounting'_succ, if_neg np26]
  have hu25 : Nat.primeCounting' (30 * q + 26) = Nat.primeCounting' (30 * q + 25) + 0 := by rw [show 30 * q + 26 = (30 * q + 25) + 1 from rfl, primeCounting'_succ, if_neg np25]
  have hu24 : Nat.primeCounting' (30 * q + 25) = Nat.primeCounting' (30 * q + 24) + 0 := by rw [show 30 * q + 25 = (30 * q + 24) + 1 from rfl, primeCounting'_succ, if_neg np24]
  have hu23 : Nat.primeCounting' (30 * q + 24) = Nat.primeCounting' (30 * q + 23) + isP (30 * q + 23) := by rw [show 30 * q + 24 = (30 * q + 23) + 1 from rfl, primeCounting'_succ, h23]
  have hu22 : Nat.primeCounting' (30 * q + 23) = Nat.primeCounting' (30 * q + 22) + 0 := by rw [show 30 * q + 23 = (30 * q + 22) + 1 from rfl, primeCounting'_succ, if_neg np22]
  have hu21 : Nat.primeCounting' (30 * q + 22) = Nat.primeCounting' (30 * q + 21) + 0 := by rw [show 30 * q + 22 = (30 * q + 21) + 1 from rfl, primeCounting'_succ, if_neg np21]
  have hu20 : Nat.primeCounting' (30 * q + 21) = Nat.primeCounting' (30 * q + 20) + 0 := by rw [show 30 * q + 21 = (30 * q + 20) + 1 from rfl, primeCounting'_succ, if_neg np20]
  have hu19 : Nat.primeCounting' (30 * q + 20) = Nat.primeCounting' (30 * q + 19) + isP (30 * q + 19) := by rw [show 30 * q + 20 = (30 * q + 19) + 1 from rfl, primeCounting'_succ, h19]
  have hu18 : Nat.primeCounting' (30 * q + 19) = Nat.primeCounting' (30 * q + 18) + 0 := by rw [show 30 * q + 19 = (30 * q + 18) + 1 from rfl, primeCounting'_succ, if_neg np18]
  have hu17 : Nat.primeCounting' (30 * q + 18) = Nat.primeCounting' (30 * q + 17) + isP (30 * q + 17) := by rw [show 30 * q + 18 = (30 * q + 17) + 1 from rfl, primeCounting'_succ, h17]
  have hu16 : Nat.primeCounting' (30 * q + 17) = Nat.primeCounting' (30 * q + 16) + 0 := by rw [show 30 * q + 17 = (30 * q + 16) + 1 from rfl, primeCounting'_succ, if_neg np16]
  have hu15 : Nat.primeCounting' (30 * q + 16) = Nat.primeCounting' (30 * q + 15) + 0 := by rw [show 30 * q + 16 = (30 * q + 15) + 1 from rfl, primeCounting'_succ, if_neg np15]
  have hu14 : Nat.primeCounting' (30 * q + 15) = Nat.primeCounting' (30 * q + 14) + 0 := by rw [show 30 * q + 15 = (30 * q + 14) + 1 from rfl, primeCounting'_succ, if_neg np14]
  have hu13 : Nat.primeCounting' (30 * q + 14) = Nat.primeCounting' (30 * q + 13) + isP (30 * q + 13) := by rw [show 30 * q + 14 = (30 * q + 13) + 1 from rfl, primeCounting'_succ, h13]
  have hu12 : Nat.primeCounting' (30 * q + 13) = Nat.primeCounting' (30 * q + 12) + 0 := by rw [show 30 * q + 13 = (30 * q + 12) + 1 from rfl, primeCounting'_succ, if_neg np12]
  have hu11 : Nat.primeCounting' (30 * q + 12) = Nat.primeCounting' (30 * q + 11) + isP (30 * q + 11) := by rw [show 30 * q + 12 = (30 * q + 11) + 1 from rfl, primeCounting'_succ, h11]
  have hu10 : Nat.primeCounting' (30 * q + 11) = Nat.primeCounting' (30 * q + 10) + 0 := by rw [show 30 * q + 11 = (30 * q + 10) + 1 from rfl, primeCounting'_succ, if_neg np10]
  have hu9 : Nat.primeCounting' (30 * q + 10) = Nat.primeCounting' (30 * q + 9) + 0 := by rw [show 30 * q + 10 = (30 * q + 9) + 1 from rfl, primeCounting'_succ, if_neg np9]
  have hu8 : Nat.primeCounting' (30 * q + 9) = Nat.primeCounting' (30 * q + 8) + 0 := by rw [show 30 * q + 9 = (30 * q + 8) + 1 from rfl, primeCounting'_succ, if_neg np8]
  have hu7 : Nat.primeCounting' (30 * q + 8) = Nat.primeCounting' (30 * q + 7) + isP (30 * q + 7) := by rw [show 30 * q + 8 = (30 * q + 7) + 1 from rfl, primeCounting'_succ, h7]
  have hu6 : Nat.primeCounting' (30 * q + 7) = Nat.primeCounting' (30 * q + 6) + 0 := by rw [show 30 * q + 7 = (30 * q + 6) + 1 from rfl, primeCounting'_succ, if_neg np6]
  have hu5 : Nat.primeCounting' (30 * q + 6) = Nat.primeCounting' (30 * q + 5) + 0 := by rw [show 30 * q + 6 = (30 * q + 5) + 1 from rfl, primeCounting'_succ, if_neg np5]
  have hu4 : Nat.primeCounting' (30 * q + 5) = Nat.primeCounting' (30 * q + 4) + 0 := by rw [show 30 * q + 5 = (30 * q + 4) + 1 from rfl, primeCounting'_succ, if_neg np4]
  have hu3 : Nat.primeCounting' (30 * q + 4) = Nat.primeCounting' (30 * q + 3) + 0 := by rw [show 30 * q + 4 = (30 * q + 3) + 1 from rfl, primeCounting'_succ, if_neg np3]
  have hu2 : Nat.primeCounting' (30 * q + 3) = Nat.primeCounting' (30 * q + 2) + 0 := by rw [show 30 * q + 3 = (30 * q + 2) + 1 from rfl, primeCounting'_succ, if_neg np2]
  have hu1 : Nat.primeCounting' (30 * q + 2) = Nat.primeCounting' (30 * q + 1) + isP (30 * q + 1) := by rw [show 30 * q + 2 = (30 * q + 1) + 1 from rfl, primeCounting'_succ, h1]
  have hu0 : Nat.primeCounting' (30 * q + 1) = Nat.primeCounting' (30 * q) + 0 := by rw [primeCounting'_succ, if_neg np0]
  omega

private theorem countTree_eq (d b : ℕ) (h30 : 30 ∣ b) (hlo : 2503 < b)
    (hhi : b + 30 * 2 ^ d ≤ 6270000) :
    Nat.primeCounting' (b + 30 * 2 ^ d) = Nat.primeCounting' b + countTree d b := by
  induction d generalizing b with
  | zero => simpa [countTree] using block30_eq h30 hlo (by simpa using hhi)
  | succ d ih =>
    unfold countTree
    have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    rw [hsh]
    have h2d : 30 * 2 ^ (d + 1) = 30 * 2 ^ d + 30 * 2 ^ d := by ring
    have h1 := ih b h30 hlo (by omega)
    have h30' : 30 ∣ b + 30 * 2 ^ d := dvd_add h30 (dvd_mul_right 30 _)
    have h2 := ih (b + 30 * 2 ^ d) h30' (by omega) (by omega)
    rw [h2d, ← Nat.add_assoc, h2, h1, Nat.add_assoc]

private def EvHolds (ev : Ev) : Prop :=
  if ev.2.1 then ev.2.2 ∣ Nat.primeCounting' ev.1 else Nat.primeCounting' ev.1 < ev.2.2

private def checkEvAt (x pi : ℕ) : List Ev → Option (List Ev)
  | [] => some []
  | (x', kind, n) :: rest =>
    if x' == x then
      if (if kind then pi % n == 0 else decide (pi < n)) then checkEvAt x pi rest else none
    else some ((x', kind, n) :: rest)

private theorem checkEvAt_sound (x pi : ℕ) (evs evs' : List Ev)
    (hpi : Nat.primeCounting' x = pi) (h : checkEvAt x pi evs = some evs') :
    ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction evs with
  | nil =>
    simp only [checkEvAt, Option.some.injEq] at h
    exact ⟨[], by simp [h], by simp⟩
  | cons a rest ih =>
    rcases a with ⟨x', kind, n⟩
    unfold checkEvAt at h
    by_cases hxeq : x' = x
    · subst hxeq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases kind
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : pi < n
        · simp only [hlt, decide_true, ↓reduceIte] at h
          obtain ⟨pre, hpre, hall⟩ := ih h
          refine ⟨(x', false, n) :: pre, by simp [hpre], fun ev hev => ?_⟩
          rcases List.mem_cons.mp hev with rfl | hmem
          · simp [EvHolds, hpi, hlt]
          · exact hall ev hmem
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp only [↓reduceIte] at h
        by_cases hmod : pi % n = 0
        · simp only [hmod, beq_self_eq_true, ↓reduceIte] at h
          obtain ⟨pre, hpre, hall⟩ := ih h
          refine ⟨(x', true, n) :: pre, by simp [hpre], fun ev hev => ?_⟩
          rcases List.mem_cons.mp hev with rfl | hmem
          · simp [EvHolds, hpi, Nat.dvd_of_mod_eq_zero hmod]
          · exact hall ev hmem
        · have hbf : (pi % n == 0) = false := beq_false_of_ne hmod
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    · have hbf : (x' == x) = false := beq_false_of_ne hxeq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp⟩

private def walkSteps : ℕ → ℕ → ℕ → List Ev → Option (ℕ × List Ev)
  | 0, _, pi, evs => some (pi, evs)
  | k + 1, x, pi, evs =>
    match checkEvAt x pi evs with
    | none => none
    | some evs' => walkSteps k (x + 1) (pi + isPFull x) evs'

private theorem walkSteps_sound (k x pi pi' : ℕ) (evs evs' : List Ev)
    (hlo : 2503 < x) (hhi : x + k ≤ 6270000)
    (hpi : Nat.primeCounting' x = pi) (h : walkSteps k x pi evs = some (pi', evs')) :
    Nat.primeCounting' (x + k) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction k generalizing x pi pi' evs evs' with
  | zero =>
    simp only [walkSteps, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simpa [h.1] using hpi, [], by simp [h.2], by simp⟩
  | succ k ih =>
    unfold walkSteps at h
    cases hc : checkEvAt x pi evs with
    | none => rw [hc] at h; cases h
    | some evs1 =>
      rw [hc] at h
      obtain ⟨pre1, hpre1, hall1⟩ := checkEvAt_sound x pi evs evs1 hpi hc
      have hpi1 : Nat.primeCounting' (x + 1) = pi + isPFull x := by
        rw [primeCounting'_succ, hpi, isPFull_eq hlo (by omega)]
      obtain ⟨hpi2, pre2, hpre2, hall2⟩ := ih (x + 1) (pi + isPFull x) pi' evs1 evs' (by omega) (by omega) hpi1 h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpi2,
        pre1 ++ pre2, by rw [hpre1, hpre2, List.append_assoc], fun ev hev => ?_⟩
      rcases List.mem_append.mp hev with h1 | h2
      · exact hall1 ev h1
      · exact hall2 ev h2

private def walk30 (b pi : ℕ) (evs : List Ev) : Option (ℕ × List Ev) :=
  match evs with
  | [] => some (pi + block30 b, [])
  | (x', _, _) :: _ =>
    if b + 30 ≤ x' then some (pi + block30 b, evs)
    else walkSteps 30 b pi evs

private theorem walk30_sound (b pi pi' : ℕ) (evs evs' : List Ev)
    (h30 : 30 ∣ b) (hlo : 2503 < b) (hhi : b + 30 ≤ 6270000)
    (hpi : Nat.primeCounting' b = pi) (h : walk30 b pi evs = some (pi', evs')) :
    Nat.primeCounting' (b + 30) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  unfold walk30 at h
  cases evs with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [block30_eq h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
  | cons a rest =>
    rcases a with ⟨x', kind, n⟩
    dsimp only at h
    split_ifs at h with hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [block30_eq h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
    · exact walkSteps_sound 30 b pi pi' ((x', kind, n) :: rest) evs' hlo hhi hpi h

private def walkTree : ℕ → ℕ → ℕ → List Ev → Option (ℕ × List Ev)
  | 0, b, pi, evs => walk30 b pi evs
  | d + 1, b, pi, evs =>
    match evs with
    | [] => some (pi + countTree (d + 1) b, [])
    | (x', _, _) :: _ =>
      if b + 30 * (1 <<< (d + 1)) ≤ x' then
        some (pi + countTree (d + 1) b, evs)
      else
        match walkTree d b pi evs with
        | none => none
        | some (pi1, evs1) => walkTree d (b + 30 * (1 <<< d)) pi1 evs1

private theorem walkTree_sound_gen (d b pi pi' : ℕ) (evs evs' : List Ev)
    (h30 : 30 ∣ b) (hlo : 2503 < b) (hhi : b + 30 * 2 ^ d ≤ 6270000)
    (hpi : Nat.primeCounting' b = pi) (h : walkTree d b pi evs = some (pi', evs')) :
    Nat.primeCounting' (b + 30 * 2 ^ d) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction d generalizing b pi pi' evs evs' with
  | zero =>
    simpa [walkTree] using walk30_sound b pi pi' evs evs' h30 hlo (by simpa using hhi) hpi h
  | succ d ih =>
    unfold walkTree at h
    cases evs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [countTree_eq (d + 1) b h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
    | cons a rest =>
      rcases a with ⟨x', kind, n⟩
      dsimp only at h
      split_ifs at h with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨by rw [countTree_eq (d + 1) b h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
      · cases h1 : walkTree d b pi ((x', kind, n) :: rest) with
        | none => rw [h1] at h; cases h
        | some res1 =>
          rcases res1 with ⟨pi1, evs1⟩
          rw [h1] at h
          have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
          rw [hsh] at h
          have h2d : 30 * 2 ^ (d + 1) = 30 * 2 ^ d + 30 * 2 ^ d := by ring
          obtain ⟨hpi1, pre1, hpre1, hall1⟩ := ih b pi pi1 ((x', kind, n) :: rest) evs1 h30 hlo (by omega) hpi h1
          have h30' : 30 ∣ b + 30 * 2 ^ d := dvd_add h30 (dvd_mul_right 30 _)
          obtain ⟨hpi2, pre2, hpre2, hall2⟩ := ih (b + 30 * 2 ^ d) pi1 pi' evs1 evs' h30' (by omega) (by omega) hpi1 h
          refine ⟨by simpa [h2d, Nat.add_assoc] using hpi2,
            pre1 ++ pre2, by rw [hpre1, hpre2, List.append_assoc], fun ev hev => ?_⟩
          rcases List.mem_append.mp hev with ha | hb
          · exact hall1 ev ha
          · exact hall2 ev hb

private theorem walkTree_sound (d b pi pi' : ℕ) (evs : List Ev)
    (h30 : 30 ∣ b) (hlo : 2503 < b) (hhi : b + 30 * 2 ^ d ≤ 6270000)
    (hpi : Nat.primeCounting' b = pi) (h : walkTree d b pi evs = some (pi', [])) :
    Nat.primeCounting' (b + 30 * 2 ^ d) = pi' ∧ ∀ ev ∈ evs, EvHolds ev := by
  obtain ⟨hpi', pre, hpre, hall⟩ := walkTree_sound_gen d b pi pi' evs [] h30 hlo hhi hpi h
  simp only [List.append_nil] at hpre
  subst hpre
  exact ⟨hpi', hall⟩

-- Initial segment [0, 2520) using isP53
private def walkInit : ℕ → ℕ → ℕ → List Ev → Option (ℕ × List Ev)
  | 0, _, pi, evs => some (pi, evs)
  | k + 1, x, pi, evs =>
    match checkEvAt x pi evs with
    | none => none
    | some evs' => walkInit k (x + 1) (pi + if isP53 x then 1 else 0) evs'

private theorem walkInit_sound (k x pi pi' : ℕ) (evs evs' : List Ev)
    (hhi : x + k ≤ 2520) (hpi : Nat.primeCounting' x = pi)
    (h : walkInit k x pi evs = some (pi', evs')) :
    Nat.primeCounting' (x + k) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction k generalizing x pi pi' evs evs' with
  | zero =>
    simp only [walkInit, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simpa [h.1] using hpi, [], by simp [h.2], by simp⟩
  | succ k ih =>
    unfold walkInit at h
    cases hc : checkEvAt x pi evs with
    | none => rw [hc] at h; cases h
    | some evs1 =>
      rw [hc] at h
      obtain ⟨pre1, hpre1, hall1⟩ := checkEvAt_sound x pi evs evs1 hpi hc
      have hpi1 : Nat.primeCounting' (x + 1) = pi + if isP53 x then 1 else 0 := by
        rw [primeCounting'_succ, hpi]
        by_cases hp : x.Prime
        · simp [hp, (isP53_iff (by omega)).mpr hp]
        · have hf : isP53 x = false := by
            cases hb : isP53 x
            · rfl
            · exact absurd ((isP53_iff (by omega)).mp hb) hp
          simp [hp, hf]
      obtain ⟨hpi2, pre2, hpre2, hall2⟩ := ih (x + 1) _ pi' evs1 evs' (by omega) hpi1 h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpi2,
        pre1 ++ pre2, by rw [hpre1, hpre2, List.append_assoc], fun ev hev => ?_⟩
      rcases List.mem_append.mp hev with h1 | h2
      · exact hall1 ev h1
      · exact hall2 ev h2

set_option maxRecDepth 16000 in
private def initEvs : List Ev := [(2, false, 1), (2, true, 1), (3, false, 2), (3, false, 3), (3, false, 4), (4, false, 9), (4, false, 10), (4, false, 11), (5, false, 24), (5, false, 25), (5, false, 30), (5, true, 2), (6, false, 66), (6, false, 67), (6, false, 68), (6, false, 70), (6, false, 71), (6, false, 72), (7, false, 5), (7, false, 168), (7, false, 180), (7, false, 182), (7, false, 186), (7, false, 187), (7, false, 188), (7, false, 189), (7, true, 3), (8, false, 8), (8, false, 437), (8, false, 438), (8, false, 439), (8, false, 440), (8, false, 441), (8, false, 442), (9, false, 12), (9, false, 15), (9, true, 4), (10, false, 21), (10, false, 23), (11, false, 33), (11, false, 34), (11, false, 35), (11, false, 36), (12, false, 6), (12, false, 7), (12, false, 51), (12, false, 53), (12, false, 54), (12, false, 55), (12, false, 56), (12, false, 57), (12, false, 59), (12, false, 60), (13, false, 84), (13, false, 90), (13, false, 91), (13, false, 93), (13, false, 94), (14, false, 13), (14, false, 14), (14, false, 140), (14, false, 141), (15, false, 16), (15, false, 17), (15, false, 18), (15, false, 219), (15, false, 220), (15, false, 221), (16, false, 22), (17, false, 529), (18, false, 43), (18, false, 44), (18, false, 45), (18, false, 832), (19, false, 62), (19, false, 63), (20, false, 74), (20, false, 76), (20, false, 78), (20, false, 80), (20, false, 85), (20, false, 86), (21, false, 104), (21, false, 109), (22, false, 146), (22, false, 147), (23, false, 27), (23, false, 28), (23, false, 197), (23, false, 198), (23, false, 199), (24, false, 261), (24, false, 263), (24, false, 265), (25, false, 42), (25, false, 47), (25, false, 351), (25, false, 353), (26, false, 468), (26, false, 469), (27, false, 648), (27, false, 656), (28, false, 87), (28, false, 900), (28, true, 9), (29, false, 110), (31, true, 5), (31, true, 10), (32, false, 41), (32, false, 211), (34, false, 19), (34, false, 20), (34, false, 61), (34, false, 334), (34, false, 336), (34, false, 337), (34, true, 11), (35, false, 416), (36, false, 88), (37, false, 31), (37, false, 675), (38, false, 124), (38, false, 126), (38, false, 812), (38, false, 818), (39, false, 37), (39, false, 38), (39, false, 39), (39, false, 40), (39, false, 150), (39, false, 155), (40, false, 178), (41, false, 52), (42, false, 258), (42, false, 259), (42, false, 260), (42, false, 262), (43, false, 26), (43, false, 73), (43, false, 308), (43, false, 309), (43, false, 311), (43, false, 314), (44, false, 29), (44, false, 373), (45, false, 99), (46, false, 523), (46, false, 540), (47, false, 636), (48, false, 153), (49, false, 907), (49, false, 908), (49, false, 911), (50, false, 209), (50, false, 212), (51, false, 234), (52, false, 82), (53, false, 324), (53, false, 328), (54, false, 103), (54, false, 366), (54, false, 371), (55, false, 120), (55, false, 450), (56, false, 49), (56, false, 134), (56, false, 502), (56, false, 509), (56, false, 511), (57, false, 151), (57, false, 588), (57, true, 8), (58, false, 58), (58, false, 687), (58, false, 688), (58, false, 690), (58, false, 692), (59, false, 196), (60, false, 922), (61, false, 254), (62, false, 95), (63, false, 46), (63, false, 330), (64, false, 121), (65, false, 427), (67, false, 167), (67, false, 560), (67, false, 561), (67, true, 6), (68, false, 184), (69, false, 208), (69, false, 709), (70, false, 237), (70, false, 813), (71, false, 97), (71, false, 98), (71, false, 100), (71, false, 923), (73, false, 117), (74, false, 133), (74, false, 135), (74, false, 372), (75, false, 406), (75, false, 409), (76, false, 156), (77, false, 75), (77, false, 514), (77, false, 516), (77, false, 518), (77, false, 519), (78, false, 195), (78, false, 583), (78, false, 584), (78, true, 7), (79, false, 89), (79, false, 216), (80, false, 734), (80, false, 735), (80, false, 740), (81, false, 50), (81, false, 809), (82, false, 119), (82, false, 300), (82, false, 905), (82, false, 906), (83, false, 129), (83, false, 130), (83, false, 131), (84, false, 64), (84, false, 139), (85, false, 154), (85, false, 157), (85, false, 392), (85, false, 395), (87, false, 477), (87, false, 479), (88, false, 202), (88, false, 531), (89, false, 591), (90, false, 666), (91, false, 270), (91, false, 718), (91, false, 719), (92, false, 288), (92, false, 289), (92, false, 797), (92, false, 799), (93, false, 318), (93, false, 876), (94, false, 975), (95, false, 159), (96, false, 174), (96, false, 414), (96, false, 415), (97, false, 190), (97, false, 191), (97, false, 454), (97, true, 12), (97, true, 24), (98, false, 96), (98, false, 488), (98, false, 490), (98, false, 492), (98, false, 493), (99, false, 106), (99, false, 541), (100, false, 32), (100, false, 112), (100, false, 605), (101, false, 647), (101, true, 25), (102, false, 284), (102, false, 701), (102, false, 702), (102, false, 704), (102, false, 714), (103, false, 301), (104, false, 77), (104, false, 847), (104, false, 853), (104, false, 854), (105, false, 81), (105, false, 162), (105, false, 164), (105, false, 938), (107, false, 183), (108, false, 203), (108, false, 204), (108, false, 460), (109, false, 225), (109, false, 500), (110, false, 236), (110, false, 553), (111, false, 125), (111, false, 251), (112, false, 629), (112, false, 630), (113, false, 294), (115, false, 344), (115, false, 345), (115, false, 346), (116, false, 176), (117, false, 962), (117, false, 969), (118, false, 432), (119, false, 461), (121, false, 127), (121, false, 249), (121, true, 15), (121, true, 30), (123, false, 628), (124, false, 681), (125, false, 165), (125, false, 327), (126, false, 355), (126, false, 789), (126, false, 790), (126, false, 793), (128, false, 200), (128, false, 402), (128, false, 914), (130, false, 470), (131, false, 497), (133, false, 280), (133, false, 572), (134, false, 296), (135, false, 92), (135, false, 166), (135, false, 658), (138, false, 113), (138, false, 811), (140, false, 939), (141, false, 235), (142, false, 491), (146, false, 173), (147, false, 338), (147, false, 339), (148, false, 360), (149, false, 773), (151, false, 128), (151, false, 431), (151, false, 889), (152, false, 137), (152, false, 246), (152, false, 457), (152, false, 949), (153, false, 257), (154, false, 271), (154, false, 272), (154, false, 275), (154, false, 276), (155, false, 292), (155, false, 551), (156, false, 585), (157, false, 69), (157, false, 108), (157, false, 181), (157, false, 625), (158, false, 342), (159, false, 367), (159, false, 370), (159, false, 700), (160, false, 122), (160, false, 388), (161, false, 83), (161, false, 224), (162, false, 428), (162, false, 838), (162, false, 843), (163, false, 453), (164, false, 266), (165, false, 65), (165, false, 278), (167, false, 111), (167, false, 576), (169, false, 349), (170, false, 364), (170, true, 13), (172, false, 229), (172, false, 230), (173, false, 145), (175, false, 101), (175, false, 160), (176, false, 279), (177, false, 527), (179, false, 333), (181, false, 359), (182, false, 138), (182, false, 686), (183, false, 144), (183, false, 723), (183, false, 725), (183, true, 14), (184, false, 766), (186, false, 464), (188, false, 295), (189, false, 317), (189, false, 545), (189, false, 546), (190, true, 21), (191, false, 207), (192, false, 213), (192, false, 214), (192, false, 623), (192, false, 624), (193, false, 227), (193, false, 374), (195, false, 48), (195, false, 244), (195, false, 245), (196, false, 105), (196, false, 434), (198, false, 480), (198, false, 844), (200, false, 940), (202, false, 573), (202, false, 574), (203, false, 142), (203, false, 352), (203, false, 357), (204, false, 635), (204, false, 637), (205, false, 663), (205, false, 669), (205, false, 670), (205, false, 671), (206, false, 158), (207, false, 741), (207, false, 742), (208, false, 79), (208, true, 23), (215, false, 102), (215, false, 612), (216, false, 238), (217, false, 250), (217, false, 399), (217, false, 401), (218, false, 169), (218, false, 171), (219, false, 118), (219, false, 736), (222, false, 839), (223, false, 315), (223, false, 882), (224, false, 332), (224, false, 537), (224, false, 538), (225, false, 222), (225, false, 223), (225, false, 965), (225, true, 16), (226, false, 589), (227, false, 619), (229, false, 172), (233, false, 481), (236, false, 549), (239, false, 620), (239, false, 621), (239, true, 17), (240, false, 651), (244, false, 302), (246, false, 325), (246, false, 326), (248, false, 552), (250, false, 383), (250, false, 384), (253, true, 18), (255, false, 201), (256, false, 475), (259, false, 850), (260, false, 116), (260, false, 893), (261, false, 375), (261, false, 918), (262, false, 177), (262, false, 600), (262, false, 601), (265, false, 286), (267, false, 148), (267, false, 210), (267, false, 726), (268, false, 482), (269, false, 329), (269, false, 784), (269, false, 786), (270, false, 163), (270, false, 233), (272, false, 247), (272, false, 559), (272, false, 562), (273, false, 581), (274, false, 132), (274, false, 185), (274, false, 599), (274, false, 942), (274, false, 943), (275, false, 615), (276, false, 418), (278, false, 304), (280, false, 483), (281, false, 505), (281, false, 506), (281, false, 508), (281, false, 772), (282, false, 520), (285, false, 578), (285, false, 579), (286, false, 397), (287, false, 960), (288, false, 639), (289, false, 664), (291, false, 473), (291, false, 707), (291, false, 708), (292, false, 231), (295, false, 252), (295, false, 815), (296, false, 558), (298, false, 913), (299, false, 941), (301, false, 999), (303, false, 123), (306, false, 358), (306, false, 522), (307, false, 136), (307, false, 806), (308, false, 379), (309, false, 107), (310, false, 592), (311, false, 925), (312, false, 633), (313, false, 986), (314, false, 226), (314, false, 228), (314, false, 321), (314, false, 679), (315, false, 697), (316, false, 721), (317, false, 350), (317, false, 507), (319, false, 194), (319, false, 796), (320, false, 819), (321, false, 568), (322, false, 287), (322, false, 291), (322, false, 408), (323, false, 419), (324, false, 217), (324, false, 218), (324, false, 306), (326, false, 463), (328, false, 343), (330, false, 761), (331, false, 782), (331, false, 783), (331, false, 785), (331, true, 22), (331, true, 33), (331, true, 66), (332, false, 385), (333, false, 836), (334, false, 860), (335, false, 603), (335, false, 606), (336, false, 435), (336, true, 67), (338, false, 179), (341, false, 498), (341, true, 34), (341, true, 68), (343, false, 115), (345, false, 290), (345, false, 567), (347, false, 598), (349, false, 323), (350, false, 243), (351, false, 990), (351, true, 35), (351, true, 70), (354, false, 273), (354, false, 737), (355, false, 206), (356, false, 161), (356, false, 285), (356, false, 393), (356, true, 71), (358, false, 413), (359, false, 848), (361, false, 631), (361, false, 632), (361, true, 36), (361, true, 72), (362, false, 650), (363, false, 253), (365, false, 268), (368, false, 215), (371, false, 232), (372, false, 609), (373, false, 627), (374, false, 456), (374, false, 917), (375, false, 347), (375, false, 659), (377, false, 695), (378, false, 720), (383, false, 312), (383, false, 587), (385, false, 617), (393, false, 760), (395, false, 240), (395, false, 422), (396, false, 322), (400, false, 484), (401, false, 682), (401, false, 683), (401, false, 950), (402, false, 376), (403, false, 524), (406, false, 310), (409, false, 335), (410, false, 458), (411, false, 881), (414, false, 957), (416, false, 297), (416, false, 298), (418, false, 313), (420, false, 152), (421, false, 825), (423, false, 866), (423, false, 867), (427, false, 386), (427, false, 691), (430, false, 749), (431, false, 564), (433, false, 594), (436, false, 472), (437, false, 368), (438, false, 667), (439, false, 293), (442, false, 739), (446, false, 597), (447, false, 269), (449, false, 642), (453, false, 953), (453, false, 956), (453, false, 959), (454, false, 192), (456, false, 255), (456, false, 762), (460, false, 277), (463, false, 887), (470, false, 448), (471, false, 794), (472, false, 114), (476, false, 389), (478, false, 937), (480, false, 205), (480, false, 424), (480, false, 973), (481, false, 569), (481, false, 751), (484, false, 281), (484, false, 798), (486, false, 149), (487, false, 489), (489, false, 678), (490, false, 407), (491, false, 933), (495, false, 348), (496, false, 459), (500, false, 501), (500, false, 652), (502, false, 404), (505, false, 724), (507, false, 996), (509, false, 788), (511, false, 817), (515, false, 685), (516, false, 699), (517, false, 425), (518, false, 274), (520, false, 756), (521, false, 771), (523, false, 377), (524, false, 305), (525, false, 390), (526, false, 660), (526, false, 859), (529, false, 143), (529, false, 542), (533, false, 363), (534, false, 193), (535, false, 241), (536, false, 485), (537, false, 820), (537, false, 821), (537, false, 822), (539, false, 852), (544, false, 443), (546, false, 754), (547, false, 471), (547, false, 604), (548, false, 616), (549, false, 626), (550, false, 823), (551, false, 834), (552, false, 411), (552, false, 851), (554, false, 888), (557, false, 727), (560, false, 768), (560, false, 774), (561, false, 486), (561, false, 792), (562, false, 256), (562, true, 51), (568, false, 705), (570, false, 575), (570, false, 577), (573, false, 610), (574, false, 391), (579, false, 869), (580, false, 543), (580, false, 884), (581, false, 354), (582, false, 365), (582, false, 712), (583, false, 936), (584, true, 53), (585, false, 476), (585, false, 602), (585, false, 763), (586, false, 991), (590, false, 654), (594, false, 445), (594, false, 901), (595, true, 27), (595, true, 54), (596, false, 248), (597, false, 380), (597, false, 595), (600, false, 398), (600, false, 780), (604, false, 534), (604, false, 845), (606, false, 689), (606, true, 55), (612, false, 487), (613, false, 403), (616, false, 828), (617, true, 28), (617, true, 56), (618, false, 677), (618, false, 862), (620, false, 303), (624, false, 753), (628, false, 645), (628, true, 19), (628, true, 57), (629, false, 655), (631, false, 550), (632, false, 452), (632, false, 871), (633, false, 175), (635, false, 316), (636, false, 264), (637, false, 757), (647, false, 382), (647, false, 897), (647, false, 898), (649, false, 396), (650, true, 59), (653, false, 992), (653, false, 993), (654, false, 646), (656, false, 361), (661, true, 20), (661, true, 60), (662, false, 928), (667, false, 430), (672, false, 878), (673, false, 891), (676, false, 499), (679, false, 791), (679, false, 980), (685, false, 703), (686, false, 582), (693, false, 299), (697, false, 565), (699, false, 886), (701, false, 495), (706, false, 981), (706, false, 983), (707, false, 539), (709, false, 680), (710, false, 849), (711, false, 865), (712, false, 879), (717, false, 517), (718, false, 961), (721, false, 378), (731, false, 954), (731, false, 955), (732, true, 43), (738, false, 710), (739, false, 593), (739, false, 722), (749, true, 44), (754, false, 896), (756, false, 521), (760, false, 548), (762, false, 829), (766, true, 45), (768, false, 515), (768, false, 745), (771, false, 533), (772, false, 963), (773, false, 972), (776, false, 400), (785, false, 951), (786, false, 547), (787, false, 242), (791, false, 855), (792, false, 356), (797, false, 777), (798, false, 544), (801, false, 341), (809, false, 916), (810, false, 638), (816, false, 580), (816, false, 693), (817, false, 590), (820, false, 614), (821, false, 746), (822, false, 449), (823, false, 765), (826, false, 556), (830, false, 841), (833, false, 513), (834, false, 319), (834, false, 744), (845, false, 433), (846, false, 369), (849, false, 282), (854, false, 808), (859, false, 320), (860, false, 872), (864, false, 649), (868, false, 267), (869, false, 987), (873, false, 731), (878, false, 778), (878, false, 929), (879, false, 944), (891, false, 920), (893, false, 672), (896, false, 827), (904, false, 769), (905, false, 478), (908, false, 496), (911, false, 381), (912, false, 716), (915, false, 340), (917, false, 764), (929, false, 640), (936, false, 816), (938, false, 170), (945, false, 775), (945, false, 776), (946, false, 423), (948, false, 283), (948, false, 429), (956, false, 644), (964, false, 978), (968, false, 634), (975, false, 801), (977, false, 387), (990, false, 447), (992, false, 715), (992, false, 979), (996, false, 362), (999, false, 661), (1009, true, 42), (1009, true, 84), (1009, true, 168), (1017, false, 394), (1019, false, 833), (1020, false, 842), (1036, false, 421), (1037, false, 874), (1041, false, 674), (1046, false, 831), (1048, false, 988), (1051, false, 755), (1052, false, 571), (1054, false, 586), (1056, false, 926), (1060, false, 968), (1068, false, 446), (1073, false, 410), (1073, false, 711), (1074, false, 837), (1075, false, 728), (1077, false, 426), (1081, false, 673), (1081, true, 90), (1081, true, 180), (1082, false, 239), (1085, false, 530), (1093, true, 26), (1093, true, 91), (1093, true, 182), (1101, false, 417), (1106, false, 875), (1107, false, 444), (1111, false, 924), (1116, false, 730), (1116, false, 970), (1117, true, 31), (1117, true, 62), (1117, true, 93), (1117, true, 186), (1121, false, 770), (1123, true, 187), (1126, false, 613), (1129, true, 47), (1129, true, 94), (1129, true, 188), (1135, true, 63), (1135, true, 189), (1138, false, 795), (1142, false, 830), (1144, false, 976), (1157, false, 966), (1161, false, 512), (1178, false, 466), (1186, false, 570), (1190, false, 525), (1191, false, 890), (1199, false, 566), (1199, false, 964), (1205, false, 467), (1208, false, 804), (1218, false, 684), (1228, false, 750), (1248, true, 29), (1266, false, 504), (1271, false, 863), (1272, false, 997), (1272, true, 41), (1275, false, 787), (1296, false, 462), (1296, false, 743), (1298, false, 526), (1300, false, 767), (1310, false, 465), (1312, false, 474), (1312, false, 528), (1313, false, 985), (1323, false, 657), (1344, false, 622), (1351, false, 948), (1354, false, 858), (1361, false, 807), (1374, false, 904), (1379, false, 835), (1383, false, 611), (1385, false, 696), (1397, false, 868), (1399, false, 994), (1406, false, 662), (1407, true, 37), (1407, true, 74), (1414, false, 563), (1418, false, 653), (1422, false, 436), (1423, false, 676), (1444, false, 420), (1445, true, 38), (1445, true, 76), (1464, false, 607), (1477, false, 668), (1483, true, 39), (1483, true, 78), (1497, false, 510), (1499, false, 892), (1504, false, 931), (1510, false, 781), (1521, false, 555), (1521, true, 40), (1521, true, 80), (1530, false, 733), (1550, false, 856), (1560, false, 405), (1571, false, 536), (1588, false, 748), (1603, false, 503), (1607, false, 857), (1616, true, 85), (1620, false, 947), (1630, false, 826), (1635, false, 952), (1635, true, 86), (1637, false, 706), (1639, false, 307), (1639, false, 883), (1682, false, 800), (1683, false, 895), (1684, false, 902), (1699, false, 554), (1700, false, 909), (1713, false, 608), (1753, false, 885), (1764, false, 451), (1790, false, 935), (1791, false, 643), (1810, false, 803), (1816, false, 919), (1821, true, 140), (1834, true, 141), (1835, false, 946), (1840, false, 814), (1847, false, 455), (1866, false, 877), (1867, false, 732), (1913, false, 412), (1957, false, 331), (2014, true, 61), (2054, false, 535), (2081, true, 52), (2081, true, 104), (2095, false, 494), (2118, false, 998), (2143, false, 974), (2155, false, 694), (2160, false, 910), (2164, false, 932), (2180, false, 864), (2181, true, 109), (2182, false, 873), (2190, false, 995), (2205, false, 779), (2211, false, 802), (2229, false, 967), (2252, false, 934), (2350, true, 87), (2351, false, 921), (2402, false, 532), (2440, false, 557), (2471, false, 805), (2505, false, 665)]

set_option maxRecDepth 32000 in set_option maxHeartbeats 4000000 in
private theorem init_ok : walkInit 2520 0 0 initEvs = some (368, []) := rfl

private theorem init_pi_ok : Nat.primeCounting' 2520 = 368 := by
  have h := walkInit_sound 2520 0 0 368 initEvs [] (by omega) (by simp [Nat.primeCounting']) init_ok
  exact h.1

private theorem init_evs_ok : ∀ ev ∈ initEvs, EvHolds ev := by
  obtain ⟨_, pre, hpre, hall⟩ := walkInit_sound 2520 0 0 368 initEvs [] (by omega) (by simp [Nat.primeCounting']) init_ok
  simp only [List.append_nil] at hpre
  subst hpre
  exact hall

set_option maxRecDepth 65536 in
private def evs0 : List Ev := [(2538, false, 729), (2552, false, 840), (2553, false, 971), (2558, false, 927), (2560, false, 759), (2566, false, 899), (2574, false, 870), (2583, false, 641), (2601, false, 989), (2656, false, 846), (2696, true, 49), (2727, false, 894), (2853, true, 46), (2859, false, 738), (2897, false, 596), (2909, false, 713), (2948, false, 698), (2953, false, 758), (2992, false, 618), (3013, false, 915), (3060, true, 437), (3067, true, 73), (3067, true, 146), (3067, true, 219), (3067, true, 438), (3068, false, 958), (3074, true, 439), (3081, true, 88), (3081, true, 110), (3081, true, 220), (3081, true, 440), (3088, true, 147), (3088, true, 441), (3095, true, 221), (3095, true, 442), (3137, false, 880), (3169, true, 32), (3259, false, 945), (3292, false, 903), (3307, true, 58), (3457, false, 810), (3493, false, 982), (3494, false, 747), (3578, false, 861), (3629, false, 930), (3867, false, 717), (3976, false, 977), (3985, false, 912), (4001, true, 50), (4183, true, 82), (4335, true, 197), (4357, true, 99), (4357, true, 198), (4379, true, 199), (4589, true, 124), (4663, true, 126), (4752, false, 752), (4769, false, 824), (5086, false, 1000), (5313, true, 64), (5460, true, 103), (5701, true, 75), (5701, true, 150), (5796, true, 95), (5891, true, 155), (6004, true, 261), (6050, true, 263), (6096, true, 265), (6356, false, 984), (6481, true, 120), (6542, true, 211), (6791, true, 97), (6861, true, 98), (6943, true, 89), (6943, true, 178), (7001, true, 100), (7192, true, 153), (7371, true, 134), (7624, true, 121), (7932, true, 77), (8425, true, 81), (8425, true, 117), (8425, true, 351), (8457, true, 151), (8465, true, 529), (8473, true, 353), (9313, true, 48), (9313, true, 96), (9640, true, 119), (9710, true, 133), (9856, true, 135), (10242, true, 209), (10389, true, 106), (10389, true, 212), (10579, true, 129), (10579, true, 258), (10620, true, 259), (10661, true, 65), (10661, true, 130), (10661, true, 260), (10743, true, 131), (10743, true, 262), (10765, true, 69), (11023, true, 167), (11023, true, 334), (11089, true, 112), (11089, true, 336), (11122, true, 337), (11369, true, 196), (11538, true, 139), (11701, true, 156), (11701, true, 234), (11701, true, 468), (11726, true, 469), (12329, true, 92), (12329, true, 184), (12937, true, 154), (12937, true, 308), (12979, true, 309), (13063, true, 311), (13189, true, 157), (13189, true, 314), (13281, true, 83), (13751, true, 125), (14145, true, 208), (14145, true, 416), (14145, true, 832), (14947, true, 159), (15016, true, 195), (15241, true, 127), (15241, true, 254), (15482, true, 113), (16040, true, 373), (16354, true, 79), (16354, true, 237), (16531, true, 174), (16849, true, 108), (16849, true, 162), (16849, true, 216), (16849, true, 324), (16849, true, 648), (17057, true, 164), (17057, true, 328), (17057, true, 656), (17575, true, 101), (17575, true, 202), (18241, true, 190), (18337, true, 191), (18427, true, 111), (19201, true, 128), (19399, true, 122), (19399, true, 183), (19399, true, 366), (19664, true, 371), (20241, true, 176), (20461, true, 165), (20461, true, 330), (20476, true, 105), (20688, true, 137), (21722, true, 203), (21829, true, 102), (21829, true, 204), (22245, true, 166), (23536, true, 523), (24301, true, 225), (24301, true, 270), (24301, true, 300), (24301, true, 450), (24301, true, 540), (24301, true, 675), (24301, true, 900), (24941, true, 145), (24979, true, 138), (25086, true, 173), (25401, true, 200), (25725, true, 118), (25725, true, 236), (26209, true, 144), (26209, true, 288), (26300, true, 289), (27157, true, 372), (27329, true, 427), (27611, true, 251), (27611, true, 502), (27841, true, 160), (27996, true, 509), (28106, true, 511), (28237, true, 181), (28685, true, 142), (28685, true, 284), (29257, true, 318), (29257, true, 636), (29881, true, 249), (30045, true, 116), (30045, true, 406), (30045, true, 812), (30267, true, 409), (30267, true, 818), (30703, true, 301), (32391, true, 158), (32901, true, 235), (32929, true, 294), (32929, true, 392), (32929, true, 588), (32957, true, 107), (33181, true, 395), (35841, true, 224), (36037, true, 132), (36674, true, 169), (36961, true, 280), (36961, true, 560), (37027, true, 561), (37108, true, 171), (37147, true, 123), (37147, true, 246), (39065, true, 257), (39065, true, 514), (39160, true, 229), (39160, true, 687), (39217, true, 172), (39217, true, 344), (39217, true, 516), (39217, true, 688), (39331, true, 115), (39331, true, 207), (39331, true, 230), (39331, true, 345), (39331, true, 414), (39331, true, 690), (39369, true, 148), (39369, true, 296), (39369, true, 518), (39426, true, 415), (39445, true, 346), (39445, true, 519), (39445, true, 692), (40549, true, 327), (40684, true, 213), (40875, true, 214), (41023, true, 477), (41195, true, 479), (41464, true, 271), (41617, true, 136), (41617, true, 272), (42076, true, 275), (42229, true, 276), (43359, true, 266), (43537, true, 907), (43585, true, 227), (43585, true, 454), (43585, true, 908), (43729, true, 911), (43848, true, 163), (44376, true, 355), (44892, true, 583), (44969, true, 292), (44969, true, 584), (45593, true, 278), (46198, true, 177), (46198, true, 531), (47337, true, 244), (47337, true, 488), (47531, true, 245), (47531, true, 490), (47725, true, 492), (47822, true, 493), (48213, true, 709), (48826, true, 279), (49221, true, 460), (49349, true, 338), (49495, true, 339), (49729, true, 222), (49953, true, 223), (50506, true, 185), (50545, true, 432), (51055, true, 201), (51055, true, 402), (51171, true, 238), (52009, true, 591), (52921, true, 360), (53019, true, 541), (53695, true, 114), (53695, true, 342), (54001, true, 250), (54001, true, 500), (54399, true, 461), (54399, true, 922), (55166, true, 295), (55861, true, 210), (56098, true, 813), (57156, true, 161), (57987, true, 367), (57987, true, 734), (58066, true, 735), (58461, true, 370), (58461, true, 740), (58633, true, 349), (59275, true, 333), (59275, true, 666), (59597, true, 317), (59896, true, 605), (60278, true, 553), (60324, true, 179), (60631, true, 470), (61517, true, 364), (61693, true, 194), (61693, true, 388), (62678, true, 233), (63689, true, 152), (64611, true, 497), (64611, true, 923), (64621, true, 359), (64621, true, 718), (64651, true, 431), (64701, true, 647), (64711, true, 719), (64721, true, 809), (66938, true, 247), (67222, true, 231), (68909, true, 428), (69008, true, 457), (69232, true, 491), (69820, true, 629), (69931, true, 315), (69931, true, 630), (70092, true, 217), (70415, true, 218), (70739, true, 226), (70802, true, 701), (70903, true, 702), (71105, true, 352), (71105, true, 704), (71365, true, 228), (71809, true, 374), (72115, true, 357), (72115, true, 714), (72266, true, 149), (72528, true, 797), (72710, true, 799), (72925, true, 206), (73306, true, 905), (73387, true, 302), (73387, true, 453), (73387, true, 906), (74037, true, 332), (74089, true, 252), (75505, true, 143), (75505, true, 286), (75505, true, 572), (76617, true, 628), (78906, true, 215), (79626, true, 325), (79871, true, 326), (80593, true, 876), (83764, true, 681), (84209, true, 304), (84631, true, 434), (84808, true, 243), (84855, true, 551), (85841, true, 232), (85841, true, 464), (86185, true, 399), (86617, true, 401), (86977, true, 192), (87242, true, 847), (87860, true, 853), (87963, true, 854), (88173, true, 329), (88173, true, 658), (90676, true, 585), (90676, true, 975), (91587, true, 253), (92128, true, 287), (92753, true, 527), (93412, true, 291), (94561, true, 240), (94561, true, 480), (95368, true, 383), (95617, true, 384), (95617, true, 576), (96370, true, 273), (97501, true, 375), (97501, true, 625), (97553, true, 268), (97553, true, 938), (98196, true, 205), (98626, true, 789), (98751, true, 790), (98839, true, 306), (99126, true, 793), (99761, true, 290), (100474, true, 321), (101176, true, 285), (102461, true, 545), (102649, true, 546), (102870, true, 193), (109191, true, 358), (110601, true, 175), (110601, true, 350), (110601, true, 700), (111108, true, 811), (111593, true, 481), (111593, true, 962), (112162, true, 343), (112405, true, 323), (112405, true, 969), (113146, true, 397), (114405, true, 773), (114951, true, 418), (115174, true, 573), (115375, true, 574), (116026, true, 255), (116079, true, 914), (116354, true, 379), (118994, true, 623), (119185, true, 312), (119185, true, 624), (119752, true, 537), (119975, true, 269), (119975, true, 538), (121126, true, 475), (123256, true, 297), (123671, true, 298), (124167, true, 686)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg0_ok : walkTree 12 2520 368 evs0 = some (11769, []) := rfl
set_option maxRecDepth 65536 in
private def evs1 : List Ev := [(125551, true, 310), (127144, true, 277), (127191, true, 322), (127436, true, 385), (128335, true, 293), (128695, true, 241), (128695, true, 482), (128906, true, 635), (129016, true, 549), (129312, true, 637), (129779, true, 347), (130522, true, 313), (130522, true, 939), (130969, true, 408), (130969, true, 612), (131587, true, 723), (131951, true, 725), (132526, true, 589), (133351, true, 889), (134758, true, 483), (134919, true, 419), (134919, true, 838), (135253, true, 663), (135724, true, 281), (135724, true, 843), (136345, true, 552), (136477, true, 669), (136681, true, 335), (136681, true, 670), (136885, true, 671), (137171, true, 473), (139516, true, 393), (139895, true, 619), (140179, true, 766), (141401, true, 505), (141659, true, 274), (141681, true, 506), (142241, true, 508), (143300, true, 949), (143617, true, 256), (145726, true, 435), (146121, true, 520), (147442, true, 413), (147561, true, 248), (147561, true, 620), (147799, true, 621), (150476, true, 463), (150777, true, 376), (151490, true, 559), (152303, true, 562), (152647, true, 741), (152853, true, 742), (155590, true, 651), (156601, true, 600), (156862, true, 601), (158033, true, 581), (159211, true, 522), (159291, true, 170), (159516, true, 305), (160213, true, 507), (160449, true, 368), (160449, true, 736), (163528, true, 599), (164153, true, 578), (164437, true, 386), (164437, true, 579), (164611, true, 558), (166269, true, 422), (166269, true, 844), (167641, true, 264), (168511, true, 615), (169321, true, 498), (170089, true, 456), (171913, true, 348), (181761, true, 568), (182929, true, 592), (183394, true, 639), (184776, true, 389), (185420, true, 839), (187061, true, 940), (187323, true, 458), (187558, true, 303), (190213, true, 242), (191233, true, 664), (193117, true, 363), (193117, true, 484), (193117, true, 726), (195049, true, 567), (195805, true, 882), (196795, true, 377), (196864, true, 633), (199024, true, 407), (200345, true, 316), (201403, true, 603), (202405, true, 404), (202405, true, 606), (203097, true, 424), (204361, true, 390), (205031, true, 707), (205321, true, 354), (205321, true, 472), (205321, true, 708), (206909, true, 299), (206909, true, 598), (210113, true, 448), (210113, true, 784), (210649, true, 524), (210649, true, 786), (212066, true, 365), (212528, true, 679), (216161, true, 772), (216161, true, 965), (218859, true, 697), (219301, true, 425), (219301, true, 850), (224044, true, 391), (224235, true, 587), (225940, true, 609), (226462, true, 411), (226481, true, 380), (227116, true, 721), (227161, true, 631), (227206, true, 459), (227521, true, 632), (231288, true, 893), (231490, true, 267), (233245, true, 627), (234651, true, 650), (236456, true, 361), (236929, true, 617), (237655, true, 489), (238403, true, 398), (238681, true, 918), (239137, true, 282), (239611, true, 815), (240550, true, 443), (242521, true, 564), (246467, true, 659), (246637, true, 403), (246637, true, 806), (246773, true, 382)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg1_ok : walkTree 12 125400 11769 evs1 = some (21901, []) := rfl
set_option maxRecDepth 65536 in
private def evs2 : List Ev := [(250000, true, 501), (250370, true, 761), (253129, true, 796), (256609, true, 396), (256609, true, 594), (257167, true, 471), (257167, true, 942), (257440, true, 943), (258061, true, 782), (258360, true, 239), (258391, true, 783), (259051, true, 785), (259476, true, 485), (260162, true, 737), (261262, true, 819), (261321, true, 695), (263886, true, 445), (265666, true, 597), (265728, true, 319), (268002, true, 283), (271162, true, 913), (271441, true, 720), (272161, true, 378), (272161, true, 486), (272801, true, 341), (272801, true, 682), (273121, true, 569), (273201, true, 683), (274561, true, 320), (274561, true, 960), (277553, true, 836), (277985, true, 476), (280419, true, 941), (281597, true, 356), (285213, true, 452), (286177, true, 542), (286381, true, 430), (286381, true, 860), (286751, true, 925), (287617, true, 642), (291480, true, 667), (294367, true, 691), (297558, true, 487), (297921, true, 760), (299701, true, 999), (303585, true, 848), (307633, true, 986), (310001, true, 400), (310761, true, 340), (311806, true, 369), (314398, true, 543), (321322, true, 749), (322003, true, 534), (325349, true, 652), (325900, true, 739), (327176, true, 575), (328314, true, 577), (329785, true, 604), (330865, true, 678), (336826, true, 499), (336953, true, 616), (342042, true, 917), (343049, true, 626), (346501, true, 495), (346501, true, 550), (346501, true, 660), (346501, true, 825), (346501, true, 990), (346711, true, 381), (346711, true, 762), (348921, true, 610), (351569, true, 602), (352091, true, 685), (354621, true, 595), (359986, true, 699), (360191, true, 362), (360481, true, 751), (361211, true, 881), (364897, true, 724), (365453, true, 433), (365453, true, 866), (365875, true, 867), (368630, true, 449), (370173, true, 517)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg2_ok : walkTree 12 248280 21901 evs2 = some (31604, []) := rfl
set_option maxRecDepth 65536 in
private def evs3 : List Ev := [(373181, true, 794), (377713, true, 387), (380001, true, 950), (380535, true, 539), (385207, true, 654), (385435, true, 798), (392365, true, 756), (393241, true, 565), (393356, true, 521), (395006, true, 515), (395242, true, 957), (398671, true, 582), (399736, true, 423), (399736, true, 705), (400305, true, 394), (400305, true, 788), (400921, true, 771), (404213, true, 727), (404416, true, 645), (406264, true, 429), (409795, true, 887), (410411, true, 533), (410931, true, 754), (411341, true, 655), (413673, true, 712), (415933, true, 548), (416671, true, 817), (416846, true, 689), (417710, true, 677), (421839, true, 646), (426817, true, 513), (429313, true, 768), (429396, true, 547), (430757, true, 953), (432113, true, 478), (432113, true, 956), (432667, true, 774), (433469, true, 959), (433569, true, 544), (435736, true, 421), (437635, true, 593), (439521, true, 410), (439521, true, 820), (440057, true, 821), (440593, true, 822), (442084, true, 447), (443521, true, 792), (445593, true, 763), (446950, true, 937), (449873, true, 496), (450976, true, 859), (451828, true, 823), (457171, true, 933), (458377, true, 426), (458377, true, 852), (458701, true, 417), (458701, true, 556), (458701, true, 834), (466068, true, 973), (467221, true, 780), (468902, true, 851), (469120, true, 753), (472701, true, 580), (475883, true, 446), (480853, true, 703), (481441, true, 590), (481441, true, 680), (481453, true, 757), (491065, true, 444), (491065, true, 888)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg3_ok : walkTree 12 371160 31604 evs3 = some (41071, []) := rfl
set_option maxRecDepth 8000 in
private def evs4 : List Ev := [(502283, true, 869), (502867, true, 307), (502867, true, 614), (503977, true, 996), (509221, true, 828), (509536, true, 845), (511837, true, 884), (516143, true, 638), (523271, true, 710), (531855, true, 862), (532837, true, 722), (534294, true, 901), (536299, true, 791), (544753, true, 936), (548483, true, 466), (549602, true, 871), (560088, true, 649), (562269, true, 467), (564796, true, 693), (571416, true, 745), (574521, true, 530), (579463, true, 897), (579736, true, 991), (580109, true, 898), (589139, true, 878), (593921, true, 512), (593921, true, 640), (598291, true, 462), (598753, true, 891), (599425, true, 672), (600122, true, 571), (601942, true, 849), (606061, true, 420), (608686, true, 465), (611721, true, 746), (613079, true, 634), (613409, true, 928), (614151, true, 865), (615021, true, 644)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg4_ok : walkTree 12 494040 41071 evs4 = some (50384, []) := rfl
set_option maxRecDepth 8000 in
private def evs5 : List Ev := [(617059, true, 586), (618429, true, 886), (618493, true, 777), (619557, true, 436), (619753, true, 744), (621415, true, 474), (624226, true, 525), (624970, true, 879), (628831, true, 765), (630870, true, 829), (631396, true, 405), (637433, true, 731), (637561, true, 504), (646785, true, 992), (647437, true, 331), (647437, true, 993), (652277, true, 716), (659679, true, 661), (664441, true, 980), (674689, true, 896), (675451, true, 570), (675451, true, 855), (678069, true, 566), (682223, true, 526), (682307, true, 778), (689038, true, 961), (689225, true, 808), (689626, true, 613), (691606, true, 981), (692209, true, 528), (693016, true, 983), (694408, true, 769), (696421, true, 954), (697151, true, 955), (697190, true, 841), (699825, true, 764), (700961, true, 674), (708566, true, 715), (726841, true, 673), (731601, true, 775), (732545, true, 776)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg5_ok : walkTree 12 616920 50384 evs5 = some (59518, []) := rfl
set_option maxRecDepth 8000 in
private def evs6 : List Ev := [(740129, true, 916), (740166, true, 827), (742474, true, 963), (745585, true, 951), (749049, true, 872), (750385, true, 972), (762193, true, 711), (762961, true, 510), (762961, true, 816), (780175, true, 801), (781873, true, 728), (787745, true, 412), (792751, true, 755), (795114, true, 451), (795520, true, 563), (805807, true, 503), (813951, true, 730), (814734, true, 929), (818801, true, 920), (828833, true, 944), (832429, true, 684), (835347, true, 622), (839931, true, 455), (841521, true, 536), (843601, true, 555), (844403, true, 611), (847995, true, 833), (856717, true, 987), (857999, true, 842), (862401, true, 770)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg6_ok : walkTree 12 739800 59518 evs6 = some (68554, []) := rfl
set_option maxRecDepth 8000 in
private def evs7 : List Ev := [(868396, true, 831), (868555, true, 657), (888042, true, 607), (898102, true, 837), (903916, true, 795), (905465, true, 874), (920251, true, 750), (925302, true, 653), (930111, true, 662), (940693, true, 554), (941815, true, 978), (947031, true, 830), (961273, true, 676), (962186, true, 743), (963265, true, 696), (966876, true, 875), (970190, true, 979), (970429, true, 804), (976931, true, 926)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg7_ok : walkTree 12 862680 68554 evs7 = some (77461, []) := rfl
set_option maxRecDepth 8000 in
private def evs8 : List Ev := [(985969, true, 668), (996334, true, 767), (1002639, true, 787), (1025113, true, 968), (1025641, true, 924), (1034437, true, 494), (1034437, true, 988), (1040897, true, 608), (1059101, true, 890), (1081551, true, 970), (1096011, true, 863), (1097521, true, 807), (1098356, true, 535)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg8_ok : walkTree 12 985560 77461 evs8 = some (86332, []) := rfl
set_option maxRecDepth 8000 in
private def evs9 : List Ev := [(1115569, true, 976), (1116697, true, 966), (1120758, true, 733), (1150631, true, 835), (1150971, true, 643), (1154873, true, 964), (1155017, true, 706), (1160875, true, 858), (1178530, true, 781), (1187077, true, 748), (1211729, true, 868)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg9_ok : walkTree 12 1108440 86332 evs9 = some (95147, []) := rfl
set_option maxRecDepth 8000 in
private def evs10 : List Ev := [(1241193, true, 904), (1267188, true, 997), (1277333, true, 532), (1279801, true, 948), (1292321, true, 985), (1325945, true, 856), (1336217, true, 892), (1344801, true, 800), (1345555, true, 826)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg10_ok : walkTree 12 1231320 95147 evs10 = some (103848, []) := rfl
set_option maxRecDepth 8000 in
private def evs11 : List Ev := [(1358524, true, 557), (1365913, true, 732), (1376343, true, 857), (1389613, true, 994), (1399294, true, 931), (1446355, true, 883), (1452628, true, 803)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg11_ok : walkTree 12 1354200 103848 evs11 = some (112532, []) := rfl
set_option maxRecDepth 8000 in
private def evs12 : List Ev := [(1494877, true, 694), (1496947, true, 814), (1505391, true, 895), (1518067, true, 902), (1533194, true, 947), (1544392, true, 909), (1550521, true, 885), (1555569, true, 952)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg12_ok : walkTree 12 1477080 112532 evs12 = some (121126, []) := rfl
set_option maxRecDepth 8000 in
private def evs13 : List Ev := [(1635606, true, 877), (1655063, true, 641), (1665161, true, 665), (1667986, true, 919), (1672716, true, 935), (1716917, true, 779)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg13_ok : walkTree 12 1599960 121126 evs13 = some (129720, []) := rfl
set_option maxRecDepth 8000 in
private def evs14 : List Ev := [(1726017, true, 596), (1734965, true, 946), (1772421, true, 802)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg14_ok : walkTree 12 1722840 129720 evs14 = some (138243, []) := rfl
set_option maxRecDepth 8000 in
private def evs15 : List Ev := [(1848439, true, 618), (1849474, true, 729), (1882657, true, 864), (1904014, true, 873), (1942282, true, 759), (1964691, true, 910)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg15_ok : walkTree 12 1845720 138243 evs15 = some (146772, []) := rfl
set_option maxRecDepth 8000 in
private def evs16 : List Ev := [(1988351, true, 805), (2015917, true, 932), (2057007, true, 698), (2073405, true, 713), (2086309, true, 974)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg16_ok : walkTree 12 1968600 146772 evs16 = some (155229, []) := rfl
set_option maxRecDepth 8000 in
private def evs17 : List Ev := [(2102435, true, 934), (2109205, true, 738), (2112767, true, 998), (2142841, true, 840), (2154477, true, 967), (2164351, true, 921), (2178056, true, 995)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg17_ok : walkTree 12 2091480 155229 evs17 = some (163650, []) := rfl
set_option maxRecDepth 8000 in
private def evs18 : List Ev := [(2237617, true, 758), (2238511, true, 870), (2246131, true, 846), (2305936, true, 899)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg18_ok : walkTree 12 2214360 163650 evs18 = some (172031, []) := rfl
set_option maxRecDepth 8000 in
private def evs19 : List Ev := [(2370340, true, 927), (2437045, true, 894)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg19_ok : walkTree 12 2337240 172031 evs19 = some (180377, []) := rfl
set_option maxRecDepth 8000 in
private def evs20 : List Ev := [(2477993, true, 971), (2571401, true, 989)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg20_ok : walkTree 12 2460120 180377 evs20 = some (188726, []) := rfl
set_option maxRecDepth 8000 in
private def evs21 : List Ev := [(2609272, true, 747)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg21_ok : walkTree 12 2583000 188726 evs21 = some (197042, []) := rfl
set_option maxRecDepth 8000 in
private def evs22 : List Ev := [(2755981, true, 915), (2759681, true, 880), (2771923, true, 717), (2799361, true, 810)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg22_ok : walkTree 12 2705880 197042 evs22 = some (205322, []) := rfl
set_option maxRecDepth 8000 in
private def evs23 : List Ev := [(2938187, true, 958)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg23_ok : walkTree 12 2828760 205322 evs23 = some (213566, []) := rfl
set_option maxRecDepth 8000 in
private def evs24 : List Ev := [(2971774, true, 903)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg24_ok : walkTree 12 2951640 213566 evs24 = some (221775, []) := rfl
set_option maxRecDepth 8000 in
private def evs25 : List Ev := [(3078811, true, 945), (3079798, true, 861)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg25_ok : walkTree 12 3074520 221775 evs25 = some (230028, []) := rfl
set_option maxRecDepth 8000 in
private def evs26 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg26_ok : walkTree 12 3197400 230028 evs26 = some (238248, []) := rfl
set_option maxRecDepth 8000 in
private def evs27 : List Ev := [(3374041, true, 930), (3429145, true, 982)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg27_ok : walkTree 12 3320280 238248 evs27 = some (246450, []) := rfl
set_option maxRecDepth 8000 in
private def evs28 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg28_ok : walkTree 12 3443160 246450 evs28 = some (254481, []) := rfl
set_option maxRecDepth 8000 in
private def evs29 : List Ev := [(3572753, true, 752), (3633409, true, 912)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg29_ok : walkTree 12 3566040 254481 evs29 = some (262651, []) := rfl
set_option maxRecDepth 8000 in
private def evs30 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg30_ok : walkTree 12 3688920 262651 evs30 = some (270771, []) := rfl
set_option maxRecDepth 8000 in
private def evs31 : List Ev := [(3883576, true, 977), (3928833, true, 824)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg31_ok : walkTree 12 3811800 270771 evs31 = some (278895, []) := rfl
set_option maxRecDepth 8000 in
private def evs32 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg32_ok : walkTree 12 3934680 278895 evs32 = some (286962, []) := rfl
set_option maxRecDepth 8000 in
private def evs33 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg33_ok : walkTree 12 4057560 286962 evs33 = some (295018, []) := rfl
set_option maxRecDepth 8000 in
private def evs34 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg34_ok : walkTree 12 4180440 295018 evs34 = some (303053, []) := rfl
set_option maxRecDepth 8000 in
private def evs35 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg35_ok : walkTree 12 4303320 303053 evs35 = some (311077, []) := rfl
set_option maxRecDepth 8000 in
private def evs36 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg36_ok : walkTree 12 4426200 311077 evs36 = some (319106, []) := rfl
set_option maxRecDepth 8000 in
private def evs37 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg37_ok : walkTree 12 4549080 319106 evs37 = some (327116, []) := rfl
set_option maxRecDepth 8000 in
private def evs38 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg38_ok : walkTree 12 4671960 327116 evs38 = some (335098, []) := rfl
set_option maxRecDepth 8000 in
private def evs39 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg39_ok : walkTree 12 4794840 335098 evs39 = some (343123, []) := rfl
set_option maxRecDepth 8000 in
private def evs40 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg40_ok : walkTree 12 4917720 343123 evs40 = some (351123, []) := rfl
set_option maxRecDepth 8000 in
private def evs41 : List Ev := [(5085001, true, 1000)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg41_ok : walkTree 12 5040600 351123 evs41 = some (359067, []) := rfl
set_option maxRecDepth 8000 in
private def evs42 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg42_ok : walkTree 12 5163480 359067 evs42 = some (367001, []) := rfl
set_option maxRecDepth 8000 in
private def evs43 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg43_ok : walkTree 12 5286360 367001 evs43 = some (374947, []) := rfl
set_option maxRecDepth 8000 in
private def evs44 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg44_ok : walkTree 12 5409240 374947 evs44 = some (382823, []) := rfl
set_option maxRecDepth 8000 in
private def evs45 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg45_ok : walkTree 12 5532120 382823 evs45 = some (390702, []) := rfl
set_option maxRecDepth 8000 in
private def evs46 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg46_ok : walkTree 12 5655000 390702 evs46 = some (398583, []) := rfl
set_option maxRecDepth 8000 in
private def evs47 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg47_ok : walkTree 12 5777880 398583 evs47 = some (406477, []) := rfl
set_option maxRecDepth 8000 in
private def evs48 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg48_ok : walkTree 12 5900760 406477 evs48 = some (414385, []) := rfl
set_option maxRecDepth 8000 in
private def evs49 : List Ev := []
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg49_ok : walkTree 12 6023640 414385 evs49 = some (422221, []) := rfl
set_option maxRecDepth 8000 in
private def evs50 : List Ev := [(6253321, true, 984)]
set_option maxRecDepth 8000 in set_option maxHeartbeats 4000000 in
private theorem seg50_ok : walkTree 12 6146520 422221 evs50 = some (430070, []) := rfl

private def segEvsList : List (List Ev) := [initEvs, evs0, evs1, evs2, evs3, evs4, evs5, evs6, evs7, evs8, evs9, evs10, evs11, evs12, evs13, evs14, evs15, evs16, evs17, evs18, evs19, evs20, evs21, evs22, evs23, evs24, evs25, evs26, evs27, evs28, evs29, evs30, evs31, evs32, evs33, evs34, evs35, evs36, evs37, evs38, evs39, evs40, evs41, evs42, evs43, evs44, evs45, evs46, evs47, evs48, evs49, evs50]

private theorem all_seg_evs_hold : ∀ L ∈ segEvsList, ∀ ev ∈ L, EvHolds ev := by
  have hpi0 : Nat.primeCounting' 2520 = 368 := init_pi_ok
  have hev_init : ∀ ev ∈ initEvs, EvHolds ev := init_evs_ok
  have ⟨hpi1, hev0⟩ := walkTree_sound 12 2520 368 11769 evs0 (by decide) (by omega) (by omega) hpi0 seg0_ok
  have ⟨hpi2, hev1⟩ := walkTree_sound 12 125400 11769 21901 evs1 (by decide) (by omega) (by omega) hpi1 seg1_ok
  have ⟨hpi3, hev2⟩ := walkTree_sound 12 248280 21901 31604 evs2 (by decide) (by omega) (by omega) hpi2 seg2_ok
  have ⟨hpi4, hev3⟩ := walkTree_sound 12 371160 31604 41071 evs3 (by decide) (by omega) (by omega) hpi3 seg3_ok
  have ⟨hpi5, hev4⟩ := walkTree_sound 12 494040 41071 50384 evs4 (by decide) (by omega) (by omega) hpi4 seg4_ok
  have ⟨hpi6, hev5⟩ := walkTree_sound 12 616920 50384 59518 evs5 (by decide) (by omega) (by omega) hpi5 seg5_ok
  have ⟨hpi7, hev6⟩ := walkTree_sound 12 739800 59518 68554 evs6 (by decide) (by omega) (by omega) hpi6 seg6_ok
  have ⟨hpi8, hev7⟩ := walkTree_sound 12 862680 68554 77461 evs7 (by decide) (by omega) (by omega) hpi7 seg7_ok
  have ⟨hpi9, hev8⟩ := walkTree_sound 12 985560 77461 86332 evs8 (by decide) (by omega) (by omega) hpi8 seg8_ok
  have ⟨hpi10, hev9⟩ := walkTree_sound 12 1108440 86332 95147 evs9 (by decide) (by omega) (by omega) hpi9 seg9_ok
  have ⟨hpi11, hev10⟩ := walkTree_sound 12 1231320 95147 103848 evs10 (by decide) (by omega) (by omega) hpi10 seg10_ok
  have ⟨hpi12, hev11⟩ := walkTree_sound 12 1354200 103848 112532 evs11 (by decide) (by omega) (by omega) hpi11 seg11_ok
  have ⟨hpi13, hev12⟩ := walkTree_sound 12 1477080 112532 121126 evs12 (by decide) (by omega) (by omega) hpi12 seg12_ok
  have ⟨hpi14, hev13⟩ := walkTree_sound 12 1599960 121126 129720 evs13 (by decide) (by omega) (by omega) hpi13 seg13_ok
  have ⟨hpi15, hev14⟩ := walkTree_sound 12 1722840 129720 138243 evs14 (by decide) (by omega) (by omega) hpi14 seg14_ok
  have ⟨hpi16, hev15⟩ := walkTree_sound 12 1845720 138243 146772 evs15 (by decide) (by omega) (by omega) hpi15 seg15_ok
  have ⟨hpi17, hev16⟩ := walkTree_sound 12 1968600 146772 155229 evs16 (by decide) (by omega) (by omega) hpi16 seg16_ok
  have ⟨hpi18, hev17⟩ := walkTree_sound 12 2091480 155229 163650 evs17 (by decide) (by omega) (by omega) hpi17 seg17_ok
  have ⟨hpi19, hev18⟩ := walkTree_sound 12 2214360 163650 172031 evs18 (by decide) (by omega) (by omega) hpi18 seg18_ok
  have ⟨hpi20, hev19⟩ := walkTree_sound 12 2337240 172031 180377 evs19 (by decide) (by omega) (by omega) hpi19 seg19_ok
  have ⟨hpi21, hev20⟩ := walkTree_sound 12 2460120 180377 188726 evs20 (by decide) (by omega) (by omega) hpi20 seg20_ok
  have ⟨hpi22, hev21⟩ := walkTree_sound 12 2583000 188726 197042 evs21 (by decide) (by omega) (by omega) hpi21 seg21_ok
  have ⟨hpi23, hev22⟩ := walkTree_sound 12 2705880 197042 205322 evs22 (by decide) (by omega) (by omega) hpi22 seg22_ok
  have ⟨hpi24, hev23⟩ := walkTree_sound 12 2828760 205322 213566 evs23 (by decide) (by omega) (by omega) hpi23 seg23_ok
  have ⟨hpi25, hev24⟩ := walkTree_sound 12 2951640 213566 221775 evs24 (by decide) (by omega) (by omega) hpi24 seg24_ok
  have ⟨hpi26, hev25⟩ := walkTree_sound 12 3074520 221775 230028 evs25 (by decide) (by omega) (by omega) hpi25 seg25_ok
  have ⟨hpi27, hev26⟩ := walkTree_sound 12 3197400 230028 238248 evs26 (by decide) (by omega) (by omega) hpi26 seg26_ok
  have ⟨hpi28, hev27⟩ := walkTree_sound 12 3320280 238248 246450 evs27 (by decide) (by omega) (by omega) hpi27 seg27_ok
  have ⟨hpi29, hev28⟩ := walkTree_sound 12 3443160 246450 254481 evs28 (by decide) (by omega) (by omega) hpi28 seg28_ok
  have ⟨hpi30, hev29⟩ := walkTree_sound 12 3566040 254481 262651 evs29 (by decide) (by omega) (by omega) hpi29 seg29_ok
  have ⟨hpi31, hev30⟩ := walkTree_sound 12 3688920 262651 270771 evs30 (by decide) (by omega) (by omega) hpi30 seg30_ok
  have ⟨hpi32, hev31⟩ := walkTree_sound 12 3811800 270771 278895 evs31 (by decide) (by omega) (by omega) hpi31 seg31_ok
  have ⟨hpi33, hev32⟩ := walkTree_sound 12 3934680 278895 286962 evs32 (by decide) (by omega) (by omega) hpi32 seg32_ok
  have ⟨hpi34, hev33⟩ := walkTree_sound 12 4057560 286962 295018 evs33 (by decide) (by omega) (by omega) hpi33 seg33_ok
  have ⟨hpi35, hev34⟩ := walkTree_sound 12 4180440 295018 303053 evs34 (by decide) (by omega) (by omega) hpi34 seg34_ok
  have ⟨hpi36, hev35⟩ := walkTree_sound 12 4303320 303053 311077 evs35 (by decide) (by omega) (by omega) hpi35 seg35_ok
  have ⟨hpi37, hev36⟩ := walkTree_sound 12 4426200 311077 319106 evs36 (by decide) (by omega) (by omega) hpi36 seg36_ok
  have ⟨hpi38, hev37⟩ := walkTree_sound 12 4549080 319106 327116 evs37 (by decide) (by omega) (by omega) hpi37 seg37_ok
  have ⟨hpi39, hev38⟩ := walkTree_sound 12 4671960 327116 335098 evs38 (by decide) (by omega) (by omega) hpi38 seg38_ok
  have ⟨hpi40, hev39⟩ := walkTree_sound 12 4794840 335098 343123 evs39 (by decide) (by omega) (by omega) hpi39 seg39_ok
  have ⟨hpi41, hev40⟩ := walkTree_sound 12 4917720 343123 351123 evs40 (by decide) (by omega) (by omega) hpi40 seg40_ok
  have ⟨hpi42, hev41⟩ := walkTree_sound 12 5040600 351123 359067 evs41 (by decide) (by omega) (by omega) hpi41 seg41_ok
  have ⟨hpi43, hev42⟩ := walkTree_sound 12 5163480 359067 367001 evs42 (by decide) (by omega) (by omega) hpi42 seg42_ok
  have ⟨hpi44, hev43⟩ := walkTree_sound 12 5286360 367001 374947 evs43 (by decide) (by omega) (by omega) hpi43 seg43_ok
  have ⟨hpi45, hev44⟩ := walkTree_sound 12 5409240 374947 382823 evs44 (by decide) (by omega) (by omega) hpi44 seg44_ok
  have ⟨hpi46, hev45⟩ := walkTree_sound 12 5532120 382823 390702 evs45 (by decide) (by omega) (by omega) hpi45 seg45_ok
  have ⟨hpi47, hev46⟩ := walkTree_sound 12 5655000 390702 398583 evs46 (by decide) (by omega) (by omega) hpi46 seg46_ok
  have ⟨hpi48, hev47⟩ := walkTree_sound 12 5777880 398583 406477 evs47 (by decide) (by omega) (by omega) hpi47 seg47_ok
  have ⟨hpi49, hev48⟩ := walkTree_sound 12 5900760 406477 414385 evs48 (by decide) (by omega) (by omega) hpi48 seg48_ok
  have ⟨hpi50, hev49⟩ := walkTree_sound 12 6023640 414385 422221 evs49 (by decide) (by omega) (by omega) hpi49 seg49_ok
  have ⟨hpi51, hev50⟩ := walkTree_sound 12 6146520 422221 430070 evs50 (by decide) (by omega) (by omega) hpi50 seg50_ok
  rintro L hL ev hev
  simp only [segEvsList, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hev_init ev hev
  · exact hev0 ev hev
  · exact hev1 ev hev
  · exact hev2 ev hev
  · exact hev3 ev hev
  · exact hev4 ev hev
  · exact hev5 ev hev
  · exact hev6 ev hev
  · exact hev7 ev hev
  · exact hev8 ev hev
  · exact hev9 ev hev
  · exact hev10 ev hev
  · exact hev11 ev hev
  · exact hev12 ev hev
  · exact hev13 ev hev
  · exact hev14 ev hev
  · exact hev15 ev hev
  · exact hev16 ev hev
  · exact hev17 ev hev
  · exact hev18 ev hev
  · exact hev19 ev hev
  · exact hev20 ev hev
  · exact hev21 ev hev
  · exact hev22 ev hev
  · exact hev23 ev hev
  · exact hev24 ev hev
  · exact hev25 ev hev
  · exact hev26 ev hev
  · exact hev27 ev hev
  · exact hev28 ev hev
  · exact hev29 ev hev
  · exact hev30 ev hev
  · exact hev31 ev hev
  · exact hev32 ev hev
  · exact hev33 ev hev
  · exact hev34 ev hev
  · exact hev35 ev hev
  · exact hev36 ev hev
  · exact hev37 ev hev
  · exact hev38 ev hev
  · exact hev39 ev hev
  · exact hev40 ev hev
  · exact hev41 ev hev
  · exact hev42 ev hev
  · exact hev43 ev hev
  · exact hev44 ev hev
  · exact hev45 ev hev
  · exact hev46 ev hev
  · exact hev47 ev hev
  · exact hev48 ev hev
  · exact hev49 ev hev
  · exact hev50 ev hev

-- Balanced BST for O(N log N) verification of all 1000 witnesses
private inductive EvTree
  | leaf : EvTree
  | node : Ev → EvTree → EvTree → EvTree

private def evLt (a b : Ev) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then !a.2.1
  else decide (a.2.2 < b.2.2)

private def EvTree.mem (e : Ev) : EvTree → Bool
  | .leaf => false
  | .node v l r =>
    if e == v then true
    else if evLt e v then l.mem e
    else r.mem e

private def EvTree.toListAcc : EvTree → List Ev → List Ev
  | .leaf, acc => acc
  | .node v l r, acc => l.toListAcc (v :: r.toListAcc acc)

private theorem toListAcc_mem {t : EvTree} {acc : List Ev} {e : Ev} :
    e ∈ t.toListAcc acc ↔ (e ∈ t.toListAcc [] ∨ e ∈ acc) := by
  induction t generalizing acc with
  | leaf => simp [EvTree.toListAcc]
  | node v l r ihl ihr =>
    simp only [EvTree.toListAcc]
    rw [ihl, ihl (acc := v :: r.toListAcc []), List.mem_cons, List.mem_cons, ihr]
    tauto

private theorem EvTree.mem_toList_of_mem {t : EvTree} {e : Ev} (h : t.mem e = true) :
    e ∈ t.toListAcc [] := by
  induction t with
  | leaf => simp [EvTree.mem] at h
  | node v l r ihl ihr =>
    unfold EvTree.mem at h
    by_cases heq : e = v
    · subst heq
      simp only [EvTree.toListAcc]
      rw [toListAcc_mem]
      right; exact List.mem_cons_self
    · have hbf : (e == v) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hlt
      · simp only [EvTree.toListAcc]
        rw [toListAcc_mem]
        left; exact ihl h
      · simp only [EvTree.toListAcc]
        rw [toListAcc_mem]
        right; exact List.mem_cons_of_mem v (toListAcc_mem.mpr (Or.inl (ihr h)))

set_option maxRecDepth 16000 in
private def evTree : EvTree := (.node (1620, false, 947) (.node (281, false, 505) (.node (95, false, 159) (.node (39, false, 37) (.node (15, false, 16) (.node (8, false, 440) (.node (6, false, 70) (.node (4, false, 11) (.node (3, false, 3) (.node (2, true, 1) (.node (2, false, 1) .leaf .leaf) (.node (3, false, 2) .leaf .leaf)) (.node (4, false, 9) (.node (3, false, 4) .leaf .leaf) (.node (4, false, 10) .leaf .leaf))) (.node (5, true, 2) (.node (5, false, 25) (.node (5, false, 24) .leaf .leaf) (.node (5, false, 30) .leaf .leaf)) (.node (6, false, 67) (.node (6, false, 66) .leaf .leaf) (.node (6, false, 68) .leaf .leaf)))) (.node (7, false, 187) (.node (7, false, 168) (.node (6, false, 72) (.node (6, false, 71) .leaf .leaf) (.node (7, false, 5) .leaf .leaf)) (.node (7, false, 182) (.node (7, false, 180) .leaf .leaf) (.node (7, false, 186) .leaf .leaf))) (.node (8, false, 8) (.node (7, false, 189) (.node (7, false, 188) .leaf .leaf) (.node (7, true, 3) .leaf .leaf)) (.node (8, false, 438) (.node (8, false, 437) .leaf .leaf) (.node (8, false, 439) .leaf .leaf))))) (.node (12, false, 54) (.node (11, false, 33) (.node (9, false, 15) (.node (8, false, 442) (.node (8, false, 441) .leaf .leaf) (.node (9, false, 12) .leaf .leaf)) (.node (10, false, 21) (.node (9, true, 4) .leaf .leaf) (.node (10, false, 23) .leaf .leaf))) (.node (12, false, 6) (.node (11, false, 35) (.node (11, false, 34) .leaf .leaf) (.node (11, false, 36) .leaf .leaf)) (.node (12, false, 51) (.node (12, false, 7) .leaf .leaf) (.node (12, false, 53) .leaf .leaf)))) (.node (13, false, 91) (.node (12, false, 59) (.node (12, false, 56) (.node (12, false, 55) .leaf .leaf) (.node (12, false, 57) .leaf .leaf)) (.node (13, false, 84) (.node (12, false, 60) .leaf .leaf) (.node (13, false, 90) .leaf .leaf))) (.node (14, false, 14) (.node (13, false, 94) (.node (13, false, 93) .leaf .leaf) (.node (14, false, 13) .leaf .leaf)) (.node (14, false, 141) (.node (14, false, 140) .leaf .leaf) .leaf))))) (.node (25, false, 42) (.node (20, false, 78) (.node (18, false, 43) (.node (15, false, 220) (.node (15, false, 18) (.node (15, false, 17) .leaf .leaf) (.node (15, false, 219) .leaf .leaf)) (.node (16, false, 22) (.node (15, false, 221) .leaf .leaf) (.node (17, false, 529) .leaf .leaf))) (.node (19, false, 62) (.node (18, false, 45) (.node (18, false, 44) .leaf .leaf) (.node (18, false, 832) .leaf .leaf)) (.node (20, false, 74) (.node (19, false, 63) .leaf .leaf) (.node (20, false, 76) .leaf .leaf)))) (.node (23, false, 27) (.node (21, false, 104) (.node (20, false, 85) (.node (20, false, 80) .leaf .leaf) (.node (20, false, 86) .leaf .leaf)) (.node (22, false, 146) (.node (21, false, 109) .leaf .leaf) (.node (22, false, 147) .leaf .leaf))) (.node (23, false, 199) (.node (23, false, 197) (.node (23, false, 28) .leaf .leaf) (.node (23, false, 198) .leaf .leaf)) (.node (24, false, 263) (.node (24, false, 261) .leaf .leaf) (.node (24, false, 265) .leaf .leaf))))) (.node (34, false, 19) (.node (28, false, 87) (.node (26, false, 468) (.node (25, false, 351) (.node (25, false, 47) .leaf .leaf) (.node (25, false, 353) .leaf .leaf)) (.node (27, false, 648) (.node (26, false, 469) .leaf .leaf) (.node (27, false, 656) .leaf .leaf))) (.node (31, true, 5) (.node (28, true, 9) (.node (28, false, 900) .leaf .leaf) (.node (29, false, 110) .leaf .leaf)) (.node (32, false, 41) (.node (31, true, 10) .leaf .leaf) (.node (32, false, 211) .leaf .leaf)))) (.node (36, false, 88) (.node (34, false, 336) (.node (34, false, 61) (.node (34, false, 20) .leaf .leaf) (.node (34, false, 334) .leaf .leaf)) (.node (34, true, 11) (.node (34, false, 337) .leaf .leaf) (.node (35, false, 416) .leaf .leaf))) (.node (38, false, 126) (.node (37, false, 675) (.node (37, false, 31) .leaf .leaf) (.node (38, false, 124) .leaf .leaf)) (.node (38, false, 818) (.node (38, false, 812) .leaf .leaf) .leaf)))))) (.node (67, true, 6) (.node (53, false, 324) (.node (43, false, 311) (.node (42, false, 258) (.node (39, false, 150) (.node (39, false, 39) (.node (39, false, 38) .leaf .leaf) (.node (39, false, 40) .leaf .leaf)) (.node (40, false, 178) (.node (39, false, 155) .leaf .leaf) (.node (41, false, 52) .leaf .leaf))) (.node (43, false, 26) (.node (42, false, 260) (.node (42, false, 259) .leaf .leaf) (.node (42, false, 262) .leaf .leaf)) (.node (43, false, 308) (.node (43, false, 73) .leaf .leaf) (.node (43, false, 309) .leaf .leaf)))) (.node (48, false, 153) (.node (45, false, 99) (.node (44, false, 29) (.node (43, false, 314) .leaf .leaf) (.node (44, false, 373) .leaf .leaf)) (.node (46, false, 540) (.node (46, false, 523) .leaf .leaf) (.node (47, false, 636) .leaf .leaf))) (.node (50, false, 209) (.node (49, false, 908) (.node (49, false, 907) .leaf .leaf) (.node (49, false, 911) .leaf .leaf)) (.node (51, false, 234) (.node (50, false, 212) .leaf .leaf) (.node (52, false, 82) .leaf .leaf))))) (.node (58, false, 687) (.node (56, false, 134) (.node (54, false, 371) (.node (54, false, 103) (.node (53, false, 328) .leaf .leaf) (.node (54, false, 366) .leaf .leaf)) (.node (55, false, 450) (.node (55, false, 120) .leaf .leaf) (.node (56, false, 49) .leaf .leaf))) (.node (57, false, 151) (.node (56, false, 509) (.node (56, false, 502) .leaf .leaf) (.node (56, false, 511) .leaf .leaf)) (.node (57, true, 8) (.node (57, false, 588) .leaf .leaf) (.node (58, false, 58) .leaf .leaf)))) (.node (63, false, 46) (.node (59, false, 196) (.node (58, false, 690) (.node (58, false, 688) .leaf .leaf) (.node (58, false, 692) .leaf .leaf)) (.node (61, false, 254) (.node (60, false, 922) .leaf .leaf) (.node (62, false, 95) .leaf .leaf))) (.node (67, false, 167) (.node (64, false, 121) (.node (63, false, 330) .leaf .leaf) (.node (65, false, 427) .leaf .leaf)) (.node (67, false, 561) (.node (67, false, 560) .leaf .leaf) .leaf))))) (.node (81, false, 50) (.node (76, false, 156) (.node (71, false, 100) (.node (70, false, 237) (.node (69, false, 208) (.node (68, false, 184) .leaf .leaf) (.node (69, false, 709) .leaf .leaf)) (.node (71, false, 97) (.node (70, false, 813) .leaf .leaf) (.node (71, false, 98) .leaf .leaf))) (.node (74, false, 135) (.node (73, false, 117) (.node (71, false, 923) .leaf .leaf) (.node (74, false, 133) .leaf .leaf)) (.node (75, false, 406) (.node (74, false, 372) .leaf .leaf) (.node (75, false, 409) .leaf .leaf)))) (.node (78, false, 584) (.node (77, false, 518) (.node (77, false, 514) (.node (77, false, 75) .leaf .leaf) (.node (77, false, 516) .leaf .leaf)) (.node (78, false, 195) (.node (77, false, 519) .leaf .leaf) (.node (78, false, 583) .leaf .leaf))) (.node (80, false, 734) (.node (79, false, 89) (.node (78, true, 7) .leaf .leaf) (.node (79, false, 216) .leaf .leaf)) (.node (80, false, 740) (.node (80, false, 735) .leaf .leaf) .leaf)))) (.node (87, false, 479) (.node (83, false, 131) (.node (82, false, 905) (.node (82, false, 119) (.node (81, false, 809) .leaf .leaf) (.node (82, false, 300) .leaf .leaf)) (.node (83, false, 129) (.node (82, false, 906) .leaf .leaf) (.node (83, false, 130) .leaf .leaf))) (.node (85, false, 157) (.node (84, false, 139) (.node (84, false, 64) .leaf .leaf) (.node (85, false, 154) .leaf .leaf)) (.node (85, false, 395) (.node (85, false, 392) .leaf .leaf) (.node (87, false, 477) .leaf .leaf)))) (.node (92, false, 288) (.node (90, false, 666) (.node (88, false, 531) (.node (88, false, 202) .leaf .leaf) (.node (89, false, 591) .leaf .leaf)) (.node (91, false, 718) (.node (91, false, 270) .leaf .leaf) (.node (91, false, 719) .leaf .leaf))) (.node (93, false, 318) (.node (92, false, 797) (.node (92, false, 289) .leaf .leaf) (.node (92, false, 799) .leaf .leaf)) (.node (94, false, 975) (.node (93, false, 876) .leaf .leaf) .leaf))))))) (.node (169, false, 349) (.node (125, false, 327) (.node (105, false, 162) (.node (100, false, 32) (.node (97, true, 24) (.node (97, false, 190) (.node (96, false, 414) (.node (96, false, 174) .leaf .leaf) (.node (96, false, 415) .leaf .leaf)) (.node (97, false, 454) (.node (97, false, 191) .leaf .leaf) (.node (97, true, 12) .leaf .leaf))) (.node (98, false, 492) (.node (98, false, 488) (.node (98, false, 96) .leaf .leaf) (.node (98, false, 490) .leaf .leaf)) (.node (99, false, 106) (.node (98, false, 493) .leaf .leaf) (.node (99, false, 541) .leaf .leaf)))) (.node (102, false, 704) (.node (101, true, 25) (.node (100, false, 605) (.node (100, false, 112) .leaf .leaf) (.node (101, false, 647) .leaf .leaf)) (.node (102, false, 701) (.node (102, false, 284) .leaf .leaf) (.node (102, false, 702) .leaf .leaf))) (.node (104, false, 847) (.node (103, false, 301) (.node (102, false, 714) .leaf .leaf) (.node (104, false, 77) .leaf .leaf)) (.node (104, false, 854) (.node (104, false, 853) .leaf .leaf) (.node (105, false, 81) .leaf .leaf))))) (.node (115, false, 344) (.node (109, false, 500) (.node (108, false, 203) (.node (105, false, 938) (.node (105, false, 164) .leaf .leaf) (.node (107, false, 183) .leaf .leaf)) (.node (108, false, 460) (.node (108, false, 204) .leaf .leaf) (.node (109, false, 225) .leaf .leaf))) (.node (111, false, 251) (.node (110, false, 553) (.node (110, false, 236) .leaf .leaf) (.node (111, false, 125) .leaf .leaf)) (.node (112, false, 630) (.node (112, false, 629) .leaf .leaf) (.node (113, false, 294) .leaf .leaf)))) (.node (121, false, 127) (.node (117, false, 962) (.node (115, false, 346) (.node (115, false, 345) .leaf .leaf) (.node (116, false, 176) .leaf .leaf)) (.node (118, false, 432) (.node (117, false, 969) .leaf .leaf) (.node (119, false, 461) .leaf .leaf))) (.node (123, false, 628) (.node (121, true, 15) (.node (121, false, 249) .leaf .leaf) (.node (121, true, 30) .leaf .leaf)) (.node (125, false, 165) (.node (124, false, 681) .leaf .leaf) .leaf))))) (.node (152, false, 457) (.node (138, false, 113) (.node (130, false, 470) (.node (126, false, 793) (.node (126, false, 789) (.node (126, false, 355) .leaf .leaf) (.node (126, false, 790) .leaf .leaf)) (.node (128, false, 402) (.node (128, false, 200) .leaf .leaf) (.node (128, false, 914) .leaf .leaf))) (.node (134, false, 296) (.node (133, false, 280) (.node (131, false, 497) .leaf .leaf) (.node (133, false, 572) .leaf .leaf)) (.node (135, false, 166) (.node (135, false, 92) .leaf .leaf) (.node (135, false, 658) .leaf .leaf)))) (.node (148, false, 360) (.node (142, false, 491) (.node (140, false, 939) (.node (138, false, 811) .leaf .leaf) (.node (141, false, 235) .leaf .leaf)) (.node (147, false, 338) (.node (146, false, 173) .leaf .leaf) (.node (147, false, 339) .leaf .leaf))) (.node (151, false, 889) (.node (151, false, 128) (.node (149, false, 773) .leaf .leaf) (.node (151, false, 431) .leaf .leaf)) (.node (152, false, 246) (.node (152, false, 137) .leaf .leaf) .leaf)))) (.node (159, false, 370) (.node (155, false, 551) (.node (154, false, 272) (.node (153, false, 257) (.node (152, false, 949) .leaf .leaf) (.node (154, false, 271) .leaf .leaf)) (.node (154, false, 276) (.node (154, false, 275) .leaf .leaf) (.node (155, false, 292) .leaf .leaf))) (.node (157, false, 181) (.node (157, false, 69) (.node (156, false, 585) .leaf .leaf) (.node (157, false, 108) .leaf .leaf)) (.node (158, false, 342) (.node (157, false, 625) .leaf .leaf) (.node (159, false, 367) .leaf .leaf)))) (.node (162, false, 843) (.node (161, false, 83) (.node (160, false, 122) (.node (159, false, 700) .leaf .leaf) (.node (160, false, 388) .leaf .leaf)) (.node (162, false, 428) (.node (161, false, 224) .leaf .leaf) (.node (162, false, 838) .leaf .leaf))) (.node (165, false, 278) (.node (164, false, 266) (.node (163, false, 453) .leaf .leaf) (.node (165, false, 65) .leaf .leaf)) (.node (167, false, 576) (.node (167, false, 111) .leaf .leaf) .leaf)))))) (.node (218, false, 171) (.node (195, false, 48) (.node (183, false, 725) (.node (176, false, 279) (.node (172, false, 230) (.node (170, true, 13) (.node (170, false, 364) .leaf .leaf) (.node (172, false, 229) .leaf .leaf)) (.node (175, false, 101) (.node (173, false, 145) .leaf .leaf) (.node (175, false, 160) .leaf .leaf))) (.node (182, false, 138) (.node (179, false, 333) (.node (177, false, 527) .leaf .leaf) (.node (181, false, 359) .leaf .leaf)) (.node (183, false, 144) (.node (182, false, 686) .leaf .leaf) (.node (183, false, 723) .leaf .leaf)))) (.node (190, true, 21) (.node (188, false, 295) (.node (184, false, 766) (.node (183, true, 14) .leaf .leaf) (.node (186, false, 464) .leaf .leaf)) (.node (189, false, 545) (.node (189, false, 317) .leaf .leaf) (.node (189, false, 546) .leaf .leaf))) (.node (192, false, 623) (.node (192, false, 213) (.node (191, false, 207) .leaf .leaf) (.node (192, false, 214) .leaf .leaf)) (.node (193, false, 227) (.node (192, false, 624) .leaf .leaf) (.node (193, false, 374) .leaf .leaf))))) (.node (205, false, 669) (.node (202, false, 573) (.node (196, false, 434) (.node (195, false, 245) (.node (195, false, 244) .leaf .leaf) (.node (196, false, 105) .leaf .leaf)) (.node (198, false, 844) (.node (198, false, 480) .leaf .leaf) (.node (200, false, 940) .leaf .leaf))) (.node (203, false, 357) (.node (203, false, 142) (.node (202, false, 574) .leaf .leaf) (.node (203, false, 352) .leaf .leaf)) (.node (204, false, 637) (.node (204, false, 635) .leaf .leaf) (.node (205, false, 663) .leaf .leaf)))) (.node (215, false, 102) (.node (207, false, 741) (.node (205, false, 671) (.node (205, false, 670) .leaf .leaf) (.node (206, false, 158) .leaf .leaf)) (.node (208, false, 79) (.node (207, false, 742) .leaf .leaf) (.node (208, true, 23) .leaf .leaf))) (.node (217, false, 399) (.node (216, false, 238) (.node (215, false, 612) .leaf .leaf) (.node (217, false, 250) .leaf .leaf)) (.node (218, false, 169) (.node (217, false, 401) .leaf .leaf) .leaf))))) (.node (259, false, 850) (.node (233, false, 481) (.node (224, false, 538) (.node (223, false, 315) (.node (219, false, 736) (.node (219, false, 118) .leaf .leaf) (.node (222, false, 839) .leaf .leaf)) (.node (224, false, 332) (.node (223, false, 882) .leaf .leaf) (.node (224, false, 537) .leaf .leaf))) (.node (225, true, 16) (.node (225, false, 223) (.node (225, false, 222) .leaf .leaf) (.node (225, false, 965) .leaf .leaf)) (.node (227, false, 619) (.node (226, false, 589) .leaf .leaf) (.node (229, false, 172) .leaf .leaf)))) (.node (246, false, 326) (.node (239, true, 17) (.node (239, false, 620) (.node (236, false, 549) .leaf .leaf) (.node (239, false, 621) .leaf .leaf)) (.node (244, false, 302) (.node (240, false, 651) .leaf .leaf) (.node (246, false, 325) .leaf .leaf))) (.node (253, true, 18) (.node (250, false, 383) (.node (248, false, 552) .leaf .leaf) (.node (250, false, 384) .leaf .leaf)) (.node (256, false, 475) (.node (255, false, 201) .leaf .leaf) .leaf)))) (.node (270, false, 163) (.node (265, false, 286) (.node (261, false, 918) (.node (260, false, 893) (.node (260, false, 116) .leaf .leaf) (.node (261, false, 375) .leaf .leaf)) (.node (262, false, 600) (.node (262, false, 177) .leaf .leaf) (.node (262, false, 601) .leaf .leaf))) (.node (268, false, 482) (.node (267, false, 210) (.node (267, false, 148) .leaf .leaf) (.node (267, false, 726) .leaf .leaf)) (.node (269, false, 784) (.node (269, false, 329) .leaf .leaf) (.node (269, false, 786) .leaf .leaf)))) (.node (274, false, 599) (.node (272, false, 562) (.node (272, false, 247) (.node (270, false, 233) .leaf .leaf) (.node (272, false, 559) .leaf .leaf)) (.node (274, false, 132) (.node (273, false, 581) .leaf .leaf) (.node (274, false, 185) .leaf .leaf))) (.node (276, false, 418) (.node (274, false, 943) (.node (274, false, 942) .leaf .leaf) (.node (275, false, 615) .leaf .leaf)) (.node (280, false, 483) (.node (278, false, 304) .leaf .leaf) .leaf)))))))) (.node (616, false, 828) (.node (416, false, 298) (.node (335, false, 603) (.node (314, false, 226) (.node (295, false, 815) (.node (287, false, 960) (.node (282, false, 520) (.node (281, false, 508) (.node (281, false, 506) .leaf .leaf) (.node (281, false, 772) .leaf .leaf)) (.node (285, false, 579) (.node (285, false, 578) .leaf .leaf) (.node (286, false, 397) .leaf .leaf))) (.node (291, false, 707) (.node (289, false, 664) (.node (288, false, 639) .leaf .leaf) (.node (291, false, 473) .leaf .leaf)) (.node (292, false, 231) (.node (291, false, 708) .leaf .leaf) (.node (295, false, 252) .leaf .leaf)))) (.node (307, false, 136) (.node (301, false, 999) (.node (298, false, 913) (.node (296, false, 558) .leaf .leaf) (.node (299, false, 941) .leaf .leaf)) (.node (306, false, 358) (.node (303, false, 123) .leaf .leaf) (.node (306, false, 522) .leaf .leaf))) (.node (310, false, 592) (.node (308, false, 379) (.node (307, false, 806) .leaf .leaf) (.node (309, false, 107) .leaf .leaf)) (.node (312, false, 633) (.node (311, false, 925) .leaf .leaf) (.node (313, false, 986) .leaf .leaf))))) (.node (324, false, 217) (.node (319, false, 194) (.node (315, false, 697) (.node (314, false, 321) (.node (314, false, 228) .leaf .leaf) (.node (314, false, 679) .leaf .leaf)) (.node (317, false, 350) (.node (316, false, 721) .leaf .leaf) (.node (317, false, 507) .leaf .leaf))) (.node (322, false, 287) (.node (320, false, 819) (.node (319, false, 796) .leaf .leaf) (.node (321, false, 568) .leaf .leaf)) (.node (322, false, 408) (.node (322, false, 291) .leaf .leaf) (.node (323, false, 419) .leaf .leaf)))) (.node (331, false, 785) (.node (328, false, 343) (.node (324, false, 306) (.node (324, false, 218) .leaf .leaf) (.node (326, false, 463) .leaf .leaf)) (.node (331, false, 782) (.node (330, false, 761) .leaf .leaf) (.node (331, false, 783) .leaf .leaf))) (.node (332, false, 385) (.node (331, true, 33) (.node (331, true, 22) .leaf .leaf) (.node (331, true, 66) .leaf .leaf)) (.node (334, false, 860) (.node (333, false, 836) .leaf .leaf) .leaf))))) (.node (363, false, 253) (.node (351, true, 70) (.node (343, false, 115) (.node (338, false, 179) (.node (336, false, 435) (.node (335, false, 606) .leaf .leaf) (.node (336, true, 67) .leaf .leaf)) (.node (341, true, 34) (.node (341, false, 498) .leaf .leaf) (.node (341, true, 68) .leaf .leaf))) (.node (349, false, 323) (.node (345, false, 567) (.node (345, false, 290) .leaf .leaf) (.node (347, false, 598) .leaf .leaf)) (.node (351, false, 990) (.node (350, false, 243) .leaf .leaf) (.node (351, true, 35) .leaf .leaf)))) (.node (358, false, 413) (.node (356, false, 161) (.node (354, false, 737) (.node (354, false, 273) .leaf .leaf) (.node (355, false, 206) .leaf .leaf)) (.node (356, false, 393) (.node (356, false, 285) .leaf .leaf) (.node (356, true, 71) .leaf .leaf))) (.node (361, true, 36) (.node (361, false, 631) (.node (359, false, 848) .leaf .leaf) (.node (361, false, 632) .leaf .leaf)) (.node (362, false, 650) (.node (361, true, 72) .leaf .leaf) .leaf)))) (.node (395, false, 240) (.node (375, false, 347) (.node (372, false, 609) (.node (368, false, 215) (.node (365, false, 268) .leaf .leaf) (.node (371, false, 232) .leaf .leaf)) (.node (374, false, 456) (.node (373, false, 627) .leaf .leaf) (.node (374, false, 917) .leaf .leaf))) (.node (383, false, 312) (.node (377, false, 695) (.node (375, false, 659) .leaf .leaf) (.node (378, false, 720) .leaf .leaf)) (.node (385, false, 617) (.node (383, false, 587) .leaf .leaf) (.node (393, false, 760) .leaf .leaf)))) (.node (403, false, 524) (.node (401, false, 682) (.node (396, false, 322) (.node (395, false, 422) .leaf .leaf) (.node (400, false, 484) .leaf .leaf)) (.node (401, false, 950) (.node (401, false, 683) .leaf .leaf) (.node (402, false, 376) .leaf .leaf))) (.node (411, false, 881) (.node (409, false, 335) (.node (406, false, 310) .leaf .leaf) (.node (410, false, 458) .leaf .leaf)) (.node (416, false, 297) (.node (414, false, 957) .leaf .leaf) .leaf)))))) (.node (526, false, 859) (.node (480, false, 205) (.node (446, false, 597) (.node (430, false, 749) (.node (423, false, 866) (.node (420, false, 152) (.node (418, false, 313) .leaf .leaf) (.node (421, false, 825) .leaf .leaf)) (.node (427, false, 386) (.node (423, false, 867) .leaf .leaf) (.node (427, false, 691) .leaf .leaf))) (.node (437, false, 368) (.node (433, false, 594) (.node (431, false, 564) .leaf .leaf) (.node (436, false, 472) .leaf .leaf)) (.node (439, false, 293) (.node (438, false, 667) .leaf .leaf) (.node (442, false, 739) .leaf .leaf)))) (.node (456, false, 762) (.node (453, false, 956) (.node (449, false, 642) (.node (447, false, 269) .leaf .leaf) (.node (453, false, 953) .leaf .leaf)) (.node (454, false, 192) (.node (453, false, 959) .leaf .leaf) (.node (456, false, 255) .leaf .leaf))) (.node (471, false, 794) (.node (463, false, 887) (.node (460, false, 277) .leaf .leaf) (.node (470, false, 448) .leaf .leaf)) (.node (476, false, 389) (.node (472, false, 114) .leaf .leaf) (.node (478, false, 937) .leaf .leaf))))) (.node (502, false, 404) (.node (487, false, 489) (.node (481, false, 751) (.node (480, false, 973) (.node (480, false, 424) .leaf .leaf) (.node (481, false, 569) .leaf .leaf)) (.node (484, false, 798) (.node (484, false, 281) .leaf .leaf) (.node (486, false, 149) .leaf .leaf))) (.node (495, false, 348) (.node (490, false, 407) (.node (489, false, 678) .leaf .leaf) (.node (491, false, 933) .leaf .leaf)) (.node (500, false, 501) (.node (496, false, 459) .leaf .leaf) (.node (500, false, 652) .leaf .leaf)))) (.node (518, false, 274) (.node (511, false, 817) (.node (507, false, 996) (.node (505, false, 724) .leaf .leaf) (.node (509, false, 788) .leaf .leaf)) (.node (516, false, 699) (.node (515, false, 685) .leaf .leaf) (.node (517, false, 425) .leaf .leaf))) (.node (524, false, 305) (.node (521, false, 771) (.node (520, false, 756) .leaf .leaf) (.node (523, false, 377) .leaf .leaf)) (.node (526, false, 660) (.node (525, false, 390) .leaf .leaf) .leaf))))) (.node (570, false, 577) (.node (549, false, 626) (.node (537, false, 821) (.node (534, false, 193) (.node (529, false, 542) (.node (529, false, 143) .leaf .leaf) (.node (533, false, 363) .leaf .leaf)) (.node (536, false, 485) (.node (535, false, 241) .leaf .leaf) (.node (537, false, 820) .leaf .leaf))) (.node (546, false, 754) (.node (539, false, 852) (.node (537, false, 822) .leaf .leaf) (.node (544, false, 443) .leaf .leaf)) (.node (547, false, 604) (.node (547, false, 471) .leaf .leaf) (.node (548, false, 616) .leaf .leaf)))) (.node (560, false, 774) (.node (552, false, 851) (.node (551, false, 834) (.node (550, false, 823) .leaf .leaf) (.node (552, false, 411) .leaf .leaf)) (.node (557, false, 727) (.node (554, false, 888) .leaf .leaf) (.node (560, false, 768) .leaf .leaf))) (.node (562, true, 51) (.node (561, false, 792) (.node (561, false, 486) .leaf .leaf) (.node (562, false, 256) .leaf .leaf)) (.node (570, false, 575) (.node (568, false, 705) .leaf .leaf) .leaf)))) (.node (594, false, 445) (.node (582, false, 712) (.node (580, false, 543) (.node (574, false, 391) (.node (573, false, 610) .leaf .leaf) (.node (579, false, 869) .leaf .leaf)) (.node (581, false, 354) (.node (580, false, 884) .leaf .leaf) (.node (582, false, 365) .leaf .leaf))) (.node (585, false, 602) (.node (584, true, 53) (.node (583, false, 936) .leaf .leaf) (.node (585, false, 476) .leaf .leaf)) (.node (586, false, 991) (.node (585, false, 763) .leaf .leaf) (.node (590, false, 654) .leaf .leaf)))) (.node (600, false, 780) (.node (596, false, 248) (.node (595, true, 27) (.node (594, false, 901) .leaf .leaf) (.node (595, true, 54) .leaf .leaf)) (.node (597, false, 595) (.node (597, false, 380) .leaf .leaf) (.node (600, false, 398) .leaf .leaf))) (.node (606, true, 55) (.node (604, false, 845) (.node (604, false, 534) .leaf .leaf) (.node (606, false, 689) .leaf .leaf)) (.node (613, false, 403) (.node (612, false, 487) .leaf .leaf) .leaf))))))) (.node (968, false, 634) (.node (766, true, 45) (.node (673, false, 891) (.node (636, false, 264) (.node (628, true, 19) (.node (618, false, 862) (.node (617, true, 56) (.node (617, true, 28) .leaf .leaf) (.node (618, false, 677) .leaf .leaf)) (.node (624, false, 753) (.node (620, false, 303) .leaf .leaf) (.node (628, false, 645) .leaf .leaf))) (.node (632, false, 452) (.node (629, false, 655) (.node (628, true, 57) .leaf .leaf) (.node (631, false, 550) .leaf .leaf)) (.node (633, false, 175) (.node (632, false, 871) .leaf .leaf) (.node (635, false, 316) .leaf .leaf)))) (.node (653, false, 993) (.node (647, false, 898) (.node (647, false, 382) (.node (637, false, 757) .leaf .leaf) (.node (647, false, 897) .leaf .leaf)) (.node (650, true, 59) (.node (649, false, 396) .leaf .leaf) (.node (653, false, 992) .leaf .leaf))) (.node (661, true, 60) (.node (656, false, 361) (.node (654, false, 646) .leaf .leaf) (.node (661, true, 20) .leaf .leaf)) (.node (667, false, 430) (.node (662, false, 928) .leaf .leaf) (.node (672, false, 878) .leaf .leaf))))) (.node (712, false, 879) (.node (699, false, 886) (.node (685, false, 703) (.node (679, false, 791) (.node (676, false, 499) .leaf .leaf) (.node (679, false, 980) .leaf .leaf)) (.node (693, false, 299) (.node (686, false, 582) .leaf .leaf) (.node (697, false, 565) .leaf .leaf))) (.node (707, false, 539) (.node (706, false, 981) (.node (701, false, 495) .leaf .leaf) (.node (706, false, 983) .leaf .leaf)) (.node (710, false, 849) (.node (709, false, 680) .leaf .leaf) (.node (711, false, 865) .leaf .leaf)))) (.node (739, false, 593) (.node (731, false, 954) (.node (718, false, 961) (.node (717, false, 517) .leaf .leaf) (.node (721, false, 378) .leaf .leaf)) (.node (732, true, 43) (.node (731, false, 955) .leaf .leaf) (.node (738, false, 710) .leaf .leaf))) (.node (756, false, 521) (.node (749, true, 44) (.node (739, false, 722) .leaf .leaf) (.node (754, false, 896) .leaf .leaf)) (.node (762, false, 829) (.node (760, false, 548) .leaf .leaf) .leaf))))) (.node (849, false, 282) (.node (810, false, 638) (.node (786, false, 547) (.node (772, false, 963) (.node (768, false, 745) (.node (768, false, 515) .leaf .leaf) (.node (771, false, 533) .leaf .leaf)) (.node (776, false, 400) (.node (773, false, 972) .leaf .leaf) (.node (785, false, 951) .leaf .leaf))) (.node (797, false, 777) (.node (791, false, 855) (.node (787, false, 242) .leaf .leaf) (.node (792, false, 356) .leaf .leaf)) (.node (801, false, 341) (.node (798, false, 544) .leaf .leaf) (.node (809, false, 916) .leaf .leaf)))) (.node (826, false, 556) (.node (820, false, 614) (.node (816, false, 693) (.node (816, false, 580) .leaf .leaf) (.node (817, false, 590) .leaf .leaf)) (.node (822, false, 449) (.node (821, false, 746) .leaf .leaf) (.node (823, false, 765) .leaf .leaf))) (.node (834, false, 744) (.node (833, false, 513) (.node (830, false, 841) .leaf .leaf) (.node (834, false, 319) .leaf .leaf)) (.node (846, false, 369) (.node (845, false, 433) .leaf .leaf) .leaf)))) (.node (908, false, 496) (.node (878, false, 778) (.node (864, false, 649) (.node (859, false, 320) (.node (854, false, 808) .leaf .leaf) (.node (860, false, 872) .leaf .leaf)) (.node (869, false, 987) (.node (868, false, 267) .leaf .leaf) (.node (873, false, 731) .leaf .leaf))) (.node (893, false, 672) (.node (879, false, 944) (.node (878, false, 929) .leaf .leaf) (.node (891, false, 920) .leaf .leaf)) (.node (904, false, 769) (.node (896, false, 827) .leaf .leaf) (.node (905, false, 478) .leaf .leaf)))) (.node (945, false, 775) (.node (917, false, 764) (.node (912, false, 716) (.node (911, false, 381) .leaf .leaf) (.node (915, false, 340) .leaf .leaf)) (.node (936, false, 816) (.node (929, false, 640) .leaf .leaf) (.node (938, false, 170) .leaf .leaf))) (.node (948, false, 429) (.node (946, false, 423) (.node (945, false, 776) .leaf .leaf) (.node (948, false, 283) .leaf .leaf)) (.node (964, false, 978) (.node (956, false, 644) .leaf .leaf) .leaf)))))) (.node (1190, false, 525) (.node (1081, true, 180) (.node (1041, false, 674) (.node (1009, true, 42) (.node (992, false, 715) (.node (977, false, 387) (.node (975, false, 801) .leaf .leaf) (.node (990, false, 447) .leaf .leaf)) (.node (996, false, 362) (.node (992, false, 979) .leaf .leaf) (.node (999, false, 661) .leaf .leaf))) (.node (1019, false, 833) (.node (1009, true, 168) (.node (1009, true, 84) .leaf .leaf) (.node (1017, false, 394) .leaf .leaf)) (.node (1036, false, 421) (.node (1020, false, 842) .leaf .leaf) (.node (1037, false, 874) .leaf .leaf)))) (.node (1068, false, 446) (.node (1052, false, 571) (.node (1048, false, 988) (.node (1046, false, 831) .leaf .leaf) (.node (1051, false, 755) .leaf .leaf)) (.node (1056, false, 926) (.node (1054, false, 586) .leaf .leaf) (.node (1060, false, 968) .leaf .leaf))) (.node (1075, false, 728) (.node (1073, false, 711) (.node (1073, false, 410) .leaf .leaf) (.node (1074, false, 837) .leaf .leaf)) (.node (1081, false, 673) (.node (1077, false, 426) .leaf .leaf) (.node (1081, true, 90) .leaf .leaf))))) (.node (1121, false, 770) (.node (1107, false, 444) (.node (1093, true, 91) (.node (1085, false, 530) (.node (1082, false, 239) .leaf .leaf) (.node (1093, true, 26) .leaf .leaf)) (.node (1101, false, 417) (.node (1093, true, 182) .leaf .leaf) (.node (1106, false, 875) .leaf .leaf))) (.node (1117, true, 31) (.node (1116, false, 730) (.node (1111, false, 924) .leaf .leaf) (.node (1116, false, 970) .leaf .leaf)) (.node (1117, true, 93) (.node (1117, true, 62) .leaf .leaf) (.node (1117, true, 186) .leaf .leaf)))) (.node (1138, false, 795) (.node (1129, true, 94) (.node (1126, false, 613) (.node (1123, true, 187) .leaf .leaf) (.node (1129, true, 47) .leaf .leaf)) (.node (1135, true, 63) (.node (1129, true, 188) .leaf .leaf) (.node (1135, true, 189) .leaf .leaf))) (.node (1161, false, 512) (.node (1144, false, 976) (.node (1142, false, 830) .leaf .leaf) (.node (1157, false, 966) .leaf .leaf)) (.node (1186, false, 570) (.node (1178, false, 466) .leaf .leaf) .leaf))))) (.node (1397, false, 868) (.node (1298, false, 526) (.node (1248, true, 29) (.node (1205, false, 467) (.node (1199, false, 566) (.node (1191, false, 890) .leaf .leaf) (.node (1199, false, 964) .leaf .leaf)) (.node (1218, false, 684) (.node (1208, false, 804) .leaf .leaf) (.node (1228, false, 750) .leaf .leaf))) (.node (1272, true, 41) (.node (1271, false, 863) (.node (1266, false, 504) .leaf .leaf) (.node (1272, false, 997) .leaf .leaf)) (.node (1296, false, 462) (.node (1275, false, 787) .leaf .leaf) (.node (1296, false, 743) .leaf .leaf)))) (.node (1351, false, 948) (.node (1312, false, 528) (.node (1310, false, 465) (.node (1300, false, 767) .leaf .leaf) (.node (1312, false, 474) .leaf .leaf)) (.node (1323, false, 657) (.node (1313, false, 985) .leaf .leaf) (.node (1344, false, 622) .leaf .leaf))) (.node (1379, false, 835) (.node (1361, false, 807) (.node (1354, false, 858) .leaf .leaf) (.node (1374, false, 904) .leaf .leaf)) (.node (1385, false, 696) (.node (1383, false, 611) .leaf .leaf) .leaf)))) (.node (1497, false, 510) (.node (1423, false, 676) (.node (1407, true, 74) (.node (1406, false, 662) (.node (1399, false, 994) .leaf .leaf) (.node (1407, true, 37) .leaf .leaf)) (.node (1418, false, 653) (.node (1414, false, 563) .leaf .leaf) (.node (1422, false, 436) .leaf .leaf))) (.node (1464, false, 607) (.node (1445, true, 38) (.node (1444, false, 420) .leaf .leaf) (.node (1445, true, 76) .leaf .leaf)) (.node (1483, true, 39) (.node (1477, false, 668) .leaf .leaf) (.node (1483, true, 78) .leaf .leaf)))) (.node (1550, false, 856) (.node (1521, false, 555) (.node (1504, false, 931) (.node (1499, false, 892) .leaf .leaf) (.node (1510, false, 781) .leaf .leaf)) (.node (1521, true, 80) (.node (1521, true, 40) .leaf .leaf) (.node (1530, false, 733) .leaf .leaf))) (.node (1603, false, 503) (.node (1571, false, 536) (.node (1560, false, 405) .leaf .leaf) (.node (1588, false, 748) .leaf .leaf)) (.node (1616, true, 85) (.node (1607, false, 857) .leaf .leaf) .leaf))))))))) (.node (135724, true, 843) (.node (30703, true, 301) (.node (6943, true, 89) (.node (2727, false, 894) (.node (2095, false, 494) (.node (1791, false, 643) (.node (1683, false, 895) (.node (1637, false, 706) (.node (1635, false, 952) (.node (1630, false, 826) .leaf .leaf) (.node (1635, true, 86) .leaf .leaf)) (.node (1639, false, 883) (.node (1639, false, 307) .leaf .leaf) (.node (1682, false, 800) .leaf .leaf))) (.node (1713, false, 608) (.node (1699, false, 554) (.node (1684, false, 902) .leaf .leaf) (.node (1700, false, 909) .leaf .leaf)) (.node (1764, false, 451) (.node (1753, false, 885) .leaf .leaf) (.node (1790, false, 935) .leaf .leaf)))) (.node (1866, false, 877) (.node (1834, true, 141) (.node (1816, false, 919) (.node (1810, false, 803) .leaf .leaf) (.node (1821, true, 140) .leaf .leaf)) (.node (1840, false, 814) (.node (1835, false, 946) .leaf .leaf) (.node (1847, false, 455) .leaf .leaf))) (.node (2014, true, 61) (.node (1913, false, 412) (.node (1867, false, 732) .leaf .leaf) (.node (1957, false, 331) .leaf .leaf)) (.node (2081, true, 52) (.node (2054, false, 535) .leaf .leaf) (.node (2081, true, 104) .leaf .leaf))))) (.node (2402, false, 532) (.node (2182, false, 873) (.node (2160, false, 910) (.node (2143, false, 974) (.node (2118, false, 998) .leaf .leaf) (.node (2155, false, 694) .leaf .leaf)) (.node (2180, false, 864) (.node (2164, false, 932) .leaf .leaf) (.node (2181, true, 109) .leaf .leaf))) (.node (2229, false, 967) (.node (2205, false, 779) (.node (2190, false, 995) .leaf .leaf) (.node (2211, false, 802) .leaf .leaf)) (.node (2350, true, 87) (.node (2252, false, 934) .leaf .leaf) (.node (2351, false, 921) .leaf .leaf)))) (.node (2560, false, 759) (.node (2538, false, 729) (.node (2471, false, 805) (.node (2440, false, 557) .leaf .leaf) (.node (2505, false, 665) .leaf .leaf)) (.node (2553, false, 971) (.node (2552, false, 840) .leaf .leaf) (.node (2558, false, 927) .leaf .leaf))) (.node (2601, false, 989) (.node (2574, false, 870) (.node (2566, false, 899) .leaf .leaf) (.node (2583, false, 641) .leaf .leaf)) (.node (2696, true, 49) (.node (2656, false, 846) .leaf .leaf) .leaf))))) (.node (3494, false, 747) (.node (3081, true, 88) (.node (3013, false, 915) (.node (2909, false, 713) (.node (2859, false, 738) (.node (2853, true, 46) .leaf .leaf) (.node (2897, false, 596) .leaf .leaf)) (.node (2953, false, 758) (.node (2948, false, 698) .leaf .leaf) (.node (2992, false, 618) .leaf .leaf))) (.node (3067, true, 219) (.node (3067, true, 73) (.node (3060, true, 437) .leaf .leaf) (.node (3067, true, 146) .leaf .leaf)) (.node (3068, false, 958) (.node (3067, true, 438) .leaf .leaf) (.node (3074, true, 439) .leaf .leaf)))) (.node (3137, false, 880) (.node (3088, true, 147) (.node (3081, true, 220) (.node (3081, true, 110) .leaf .leaf) (.node (3081, true, 440) .leaf .leaf)) (.node (3095, true, 221) (.node (3088, true, 441) .leaf .leaf) (.node (3095, true, 442) .leaf .leaf))) (.node (3307, true, 58) (.node (3259, false, 945) (.node (3169, true, 32) .leaf .leaf) (.node (3292, false, 903) .leaf .leaf)) (.node (3493, false, 982) (.node (3457, false, 810) .leaf .leaf) .leaf)))) (.node (5086, false, 1000) (.node (4335, true, 197) (.node (3976, false, 977) (.node (3629, false, 930) (.node (3578, false, 861) .leaf .leaf) (.node (3867, false, 717) .leaf .leaf)) (.node (4001, true, 50) (.node (3985, false, 912) .leaf .leaf) (.node (4183, true, 82) .leaf .leaf))) (.node (4589, true, 124) (.node (4357, true, 198) (.node (4357, true, 99) .leaf .leaf) (.node (4379, true, 199) .leaf .leaf)) (.node (4752, false, 752) (.node (4663, true, 126) .leaf .leaf) (.node (4769, false, 824) .leaf .leaf)))) (.node (6050, true, 263) (.node (5701, true, 150) (.node (5460, true, 103) (.node (5313, true, 64) .leaf .leaf) (.node (5701, true, 75) .leaf .leaf)) (.node (5891, true, 155) (.node (5796, true, 95) .leaf .leaf) (.node (6004, true, 261) .leaf .leaf))) (.node (6542, true, 211) (.node (6356, false, 984) (.node (6096, true, 265) .leaf .leaf) (.node (6481, true, 120) .leaf .leaf)) (.node (6861, true, 98) (.node (6791, true, 97) .leaf .leaf) .leaf)))))) (.node (16849, true, 108) (.node (11089, true, 112) (.node (9710, true, 133) (.node (8425, true, 117) (.node (7371, true, 134) (.node (7001, true, 100) (.node (6943, true, 178) .leaf .leaf) (.node (7192, true, 153) .leaf .leaf)) (.node (7932, true, 77) (.node (7624, true, 121) .leaf .leaf) (.node (8425, true, 81) .leaf .leaf))) (.node (8473, true, 353) (.node (8457, true, 151) (.node (8425, true, 351) .leaf .leaf) (.node (8465, true, 529) .leaf .leaf)) (.node (9313, true, 96) (.node (9313, true, 48) .leaf .leaf) (.node (9640, true, 119) .leaf .leaf)))) (.node (10661, true, 65) (.node (10389, true, 212) (.node (10242, true, 209) (.node (9856, true, 135) .leaf .leaf) (.node (10389, true, 106) .leaf .leaf)) (.node (10579, true, 258) (.node (10579, true, 129) .leaf .leaf) (.node (10620, true, 259) .leaf .leaf))) (.node (10743, true, 262) (.node (10661, true, 260) (.node (10661, true, 130) .leaf .leaf) (.node (10743, true, 131) .leaf .leaf)) (.node (11023, true, 167) (.node (10765, true, 69) .leaf .leaf) (.node (11023, true, 334) .leaf .leaf))))) (.node (13189, true, 314) (.node (11726, true, 469) (.node (11538, true, 139) (.node (11122, true, 337) (.node (11089, true, 336) .leaf .leaf) (.node (11369, true, 196) .leaf .leaf)) (.node (11701, true, 234) (.node (11701, true, 156) .leaf .leaf) (.node (11701, true, 468) .leaf .leaf))) (.node (12937, true, 308) (.node (12329, true, 184) (.node (12329, true, 92) .leaf .leaf) (.node (12937, true, 154) .leaf .leaf)) (.node (13063, true, 311) (.node (12979, true, 309) .leaf .leaf) (.node (13189, true, 157) .leaf .leaf)))) (.node (15241, true, 127) (.node (14145, true, 416) (.node (13751, true, 125) (.node (13281, true, 83) .leaf .leaf) (.node (14145, true, 208) .leaf .leaf)) (.node (14947, true, 159) (.node (14145, true, 832) .leaf .leaf) (.node (15016, true, 195) .leaf .leaf))) (.node (16354, true, 79) (.node (15482, true, 113) (.node (15241, true, 254) .leaf .leaf) (.node (16040, true, 373) .leaf .leaf)) (.node (16531, true, 174) (.node (16354, true, 237) .leaf .leaf) .leaf))))) (.node (24301, true, 450) (.node (19399, true, 366) (.node (17575, true, 101) (.node (16849, true, 648) (.node (16849, true, 216) (.node (16849, true, 162) .leaf .leaf) (.node (16849, true, 324) .leaf .leaf)) (.node (17057, true, 328) (.node (17057, true, 164) .leaf .leaf) (.node (17057, true, 656) .leaf .leaf))) (.node (18427, true, 111) (.node (18241, true, 190) (.node (17575, true, 202) .leaf .leaf) (.node (18337, true, 191) .leaf .leaf)) (.node (19399, true, 122) (.node (19201, true, 128) .leaf .leaf) (.node (19399, true, 183) .leaf .leaf)))) (.node (21829, true, 102) (.node (20461, true, 330) (.node (20241, true, 176) (.node (19664, true, 371) .leaf .leaf) (.node (20461, true, 165) .leaf .leaf)) (.node (20688, true, 137) (.node (20476, true, 105) .leaf .leaf) (.node (21722, true, 203) .leaf .leaf))) (.node (24301, true, 225) (.node (22245, true, 166) (.node (21829, true, 204) .leaf .leaf) (.node (23536, true, 523) .leaf .leaf)) (.node (24301, true, 300) (.node (24301, true, 270) .leaf .leaf) .leaf)))) (.node (27611, true, 502) (.node (25725, true, 118) (.node (24941, true, 145) (.node (24301, true, 675) (.node (24301, true, 540) .leaf .leaf) (.node (24301, true, 900) .leaf .leaf)) (.node (25086, true, 173) (.node (24979, true, 138) .leaf .leaf) (.node (25401, true, 200) .leaf .leaf))) (.node (26300, true, 289) (.node (26209, true, 144) (.node (25725, true, 236) .leaf .leaf) (.node (26209, true, 288) .leaf .leaf)) (.node (27329, true, 427) (.node (27157, true, 372) .leaf .leaf) (.node (27611, true, 251) .leaf .leaf)))) (.node (29257, true, 636) (.node (28237, true, 181) (.node (27996, true, 509) (.node (27841, true, 160) .leaf .leaf) (.node (28106, true, 511) .leaf .leaf)) (.node (28685, true, 284) (.node (28685, true, 142) .leaf .leaf) (.node (29257, true, 318) .leaf .leaf))) (.node (30045, true, 812) (.node (30045, true, 116) (.node (29881, true, 249) .leaf .leaf) (.node (30045, true, 406) .leaf .leaf)) (.node (30267, true, 818) (.node (30267, true, 409) .leaf .leaf) .leaf))))))) (.node (69931, true, 315) (.node (47337, true, 488) (.node (39369, true, 296) (.node (37147, true, 246) (.node (35841, true, 224) (.node (32929, true, 392) (.node (32901, true, 235) (.node (32391, true, 158) .leaf .leaf) (.node (32929, true, 294) .leaf .leaf)) (.node (32957, true, 107) (.node (32929, true, 588) .leaf .leaf) (.node (33181, true, 395) .leaf .leaf))) (.node (36961, true, 560) (.node (36674, true, 169) (.node (36037, true, 132) .leaf .leaf) (.node (36961, true, 280) .leaf .leaf)) (.node (37108, true, 171) (.node (37027, true, 561) .leaf .leaf) (.node (37147, true, 123) .leaf .leaf)))) (.node (39217, true, 688) (.node (39160, true, 687) (.node (39065, true, 514) (.node (39065, true, 257) .leaf .leaf) (.node (39160, true, 229) .leaf .leaf)) (.node (39217, true, 344) (.node (39217, true, 172) .leaf .leaf) (.node (39217, true, 516) .leaf .leaf))) (.node (39331, true, 345) (.node (39331, true, 207) (.node (39331, true, 115) .leaf .leaf) (.node (39331, true, 230) .leaf .leaf)) (.node (39331, true, 690) (.node (39331, true, 414) .leaf .leaf) (.node (39369, true, 148) .leaf .leaf))))) (.node (43359, true, 266) (.node (40875, true, 214) (.node (39445, true, 519) (.node (39426, true, 415) (.node (39369, true, 518) .leaf .leaf) (.node (39445, true, 346) .leaf .leaf)) (.node (40549, true, 327) (.node (39445, true, 692) .leaf .leaf) (.node (40684, true, 213) .leaf .leaf))) (.node (41617, true, 136) (.node (41195, true, 479) (.node (41023, true, 477) .leaf .leaf) (.node (41464, true, 271) .leaf .leaf)) (.node (42076, true, 275) (.node (41617, true, 272) .leaf .leaf) (.node (42229, true, 276) .leaf .leaf)))) (.node (44892, true, 583) (.node (43585, true, 908) (.node (43585, true, 227) (.node (43537, true, 907) .leaf .leaf) (.node (43585, true, 454) .leaf .leaf)) (.node (43848, true, 163) (.node (43729, true, 911) .leaf .leaf) (.node (44376, true, 355) .leaf .leaf))) (.node (46198, true, 177) (.node (44969, true, 584) (.node (44969, true, 292) .leaf .leaf) (.node (45593, true, 278) .leaf .leaf)) (.node (47337, true, 244) (.node (46198, true, 531) .leaf .leaf) .leaf))))) (.node (57987, true, 734) (.node (51171, true, 238) (.node (49349, true, 338) (.node (47822, true, 493) (.node (47531, true, 490) (.node (47531, true, 245) .leaf .leaf) (.node (47725, true, 492) .leaf .leaf)) (.node (48826, true, 279) (.node (48213, true, 709) .leaf .leaf) (.node (49221, true, 460) .leaf .leaf))) (.node (50506, true, 185) (.node (49729, true, 222) (.node (49495, true, 339) .leaf .leaf) (.node (49953, true, 223) .leaf .leaf)) (.node (51055, true, 201) (.node (50545, true, 432) .leaf .leaf) (.node (51055, true, 402) .leaf .leaf)))) (.node (54399, true, 461) (.node (53695, true, 114) (.node (52921, true, 360) (.node (52009, true, 591) .leaf .leaf) (.node (53019, true, 541) .leaf .leaf)) (.node (54001, true, 250) (.node (53695, true, 342) .leaf .leaf) (.node (54001, true, 500) .leaf .leaf))) (.node (56098, true, 813) (.node (55166, true, 295) (.node (54399, true, 922) .leaf .leaf) (.node (55861, true, 210) .leaf .leaf)) (.node (57987, true, 367) (.node (57156, true, 161) .leaf .leaf) .leaf)))) (.node (63689, true, 152) (.node (59896, true, 605) (.node (58633, true, 349) (.node (58461, true, 370) (.node (58066, true, 735) .leaf .leaf) (.node (58461, true, 740) .leaf .leaf)) (.node (59275, true, 666) (.node (59275, true, 333) .leaf .leaf) (.node (59597, true, 317) .leaf .leaf))) (.node (61517, true, 364) (.node (60324, true, 179) (.node (60278, true, 553) .leaf .leaf) (.node (60631, true, 470) .leaf .leaf)) (.node (61693, true, 388) (.node (61693, true, 194) .leaf .leaf) (.node (62678, true, 233) .leaf .leaf)))) (.node (64721, true, 809) (.node (64621, true, 718) (.node (64611, true, 923) (.node (64611, true, 497) .leaf .leaf) (.node (64621, true, 359) .leaf .leaf)) (.node (64701, true, 647) (.node (64651, true, 431) .leaf .leaf) (.node (64711, true, 719) .leaf .leaf))) (.node (69008, true, 457) (.node (67222, true, 231) (.node (66938, true, 247) .leaf .leaf) (.node (68909, true, 428) .leaf .leaf)) (.node (69820, true, 629) (.node (69232, true, 491) .leaf .leaf) .leaf)))))) (.node (98626, true, 789) (.node (84209, true, 304) (.node (72925, true, 206) (.node (71105, true, 704) (.node (70739, true, 226) (.node (70092, true, 217) (.node (69931, true, 630) .leaf .leaf) (.node (70415, true, 218) .leaf .leaf)) (.node (70903, true, 702) (.node (70802, true, 701) .leaf .leaf) (.node (71105, true, 352) .leaf .leaf))) (.node (72115, true, 714) (.node (71809, true, 374) (.node (71365, true, 228) .leaf .leaf) (.node (72115, true, 357) .leaf .leaf)) (.node (72528, true, 797) (.node (72266, true, 149) .leaf .leaf) (.node (72710, true, 799) .leaf .leaf)))) (.node (75505, true, 286) (.node (73387, true, 906) (.node (73387, true, 302) (.node (73306, true, 905) .leaf .leaf) (.node (73387, true, 453) .leaf .leaf)) (.node (74089, true, 252) (.node (74037, true, 332) .leaf .leaf) (.node (75505, true, 143) .leaf .leaf))) (.node (79626, true, 325) (.node (76617, true, 628) (.node (75505, true, 572) .leaf .leaf) (.node (78906, true, 215) .leaf .leaf)) (.node (80593, true, 876) (.node (79871, true, 326) .leaf .leaf) (.node (83764, true, 681) .leaf .leaf))))) (.node (91587, true, 253) (.node (86977, true, 192) (.node (85841, true, 232) (.node (84808, true, 243) (.node (84631, true, 434) .leaf .leaf) (.node (84855, true, 551) .leaf .leaf)) (.node (86185, true, 399) (.node (85841, true, 464) .leaf .leaf) (.node (86617, true, 401) .leaf .leaf))) (.node (88173, true, 329) (.node (87860, true, 853) (.node (87242, true, 847) .leaf .leaf) (.node (87963, true, 854) .leaf .leaf)) (.node (90676, true, 585) (.node (88173, true, 658) .leaf .leaf) (.node (90676, true, 975) .leaf .leaf)))) (.node (95617, true, 576) (.node (94561, true, 240) (.node (92753, true, 527) (.node (92128, true, 287) .leaf .leaf) (.node (93412, true, 291) .leaf .leaf)) (.node (95368, true, 383) (.node (94561, true, 480) .leaf .leaf) (.node (95617, true, 384) .leaf .leaf))) (.node (97553, true, 268) (.node (97501, true, 375) (.node (96370, true, 273) .leaf .leaf) (.node (97501, true, 625) .leaf .leaf)) (.node (98196, true, 205) (.node (97553, true, 938) .leaf .leaf) .leaf))))) (.node (119752, true, 537) (.node (111593, true, 962) (.node (102649, true, 546) (.node (99761, true, 290) (.node (98839, true, 306) (.node (98751, true, 790) .leaf .leaf) (.node (99126, true, 793) .leaf .leaf)) (.node (101176, true, 285) (.node (100474, true, 321) .leaf .leaf) (.node (102461, true, 545) .leaf .leaf))) (.node (110601, true, 350) (.node (109191, true, 358) (.node (102870, true, 193) .leaf .leaf) (.node (110601, true, 175) .leaf .leaf)) (.node (111108, true, 811) (.node (110601, true, 700) .leaf .leaf) (.node (111593, true, 481) .leaf .leaf)))) (.node (115375, true, 574) (.node (113146, true, 397) (.node (112405, true, 323) (.node (112162, true, 343) .leaf .leaf) (.node (112405, true, 969) .leaf .leaf)) (.node (114951, true, 418) (.node (114405, true, 773) .leaf .leaf) (.node (115174, true, 573) .leaf .leaf))) (.node (118994, true, 623) (.node (116079, true, 914) (.node (116026, true, 255) .leaf .leaf) (.node (116354, true, 379) .leaf .leaf)) (.node (119185, true, 624) (.node (119185, true, 312) .leaf .leaf) .leaf)))) (.node (129312, true, 637) (.node (127144, true, 277) (.node (123256, true, 297) (.node (119975, true, 538) (.node (119975, true, 269) .leaf .leaf) (.node (121126, true, 475) .leaf .leaf)) (.node (124167, true, 686) (.node (123671, true, 298) .leaf .leaf) (.node (125551, true, 310) .leaf .leaf))) (.node (128695, true, 241) (.node (127436, true, 385) (.node (127191, true, 322) .leaf .leaf) (.node (128335, true, 293) .leaf .leaf)) (.node (128906, true, 635) (.node (128695, true, 482) .leaf .leaf) (.node (129016, true, 549) .leaf .leaf)))) (.node (132526, true, 589) (.node (130969, true, 408) (.node (130522, true, 313) (.node (129779, true, 347) .leaf .leaf) (.node (130522, true, 939) .leaf .leaf)) (.node (131587, true, 723) (.node (130969, true, 612) .leaf .leaf) (.node (131951, true, 725) .leaf .leaf))) (.node (134919, true, 838) (.node (134758, true, 483) (.node (133351, true, 889) .leaf .leaf) (.node (134919, true, 419) .leaf .leaf)) (.node (135724, true, 281) (.node (135253, true, 663) .leaf .leaf) .leaf)))))))) (.node (449873, true, 496) (.node (258061, true, 782) (.node (195049, true, 567) (.node (159211, true, 522) (.node (145726, true, 435) (.node (139895, true, 619) (.node (136681, true, 670) (.node (136477, true, 669) (.node (136345, true, 552) .leaf .leaf) (.node (136681, true, 335) .leaf .leaf)) (.node (137171, true, 473) (.node (136885, true, 671) .leaf .leaf) (.node (139516, true, 393) .leaf .leaf))) (.node (141681, true, 506) (.node (141401, true, 505) (.node (140179, true, 766) .leaf .leaf) (.node (141659, true, 274) .leaf .leaf)) (.node (143300, true, 949) (.node (142241, true, 508) .leaf .leaf) (.node (143617, true, 256) .leaf .leaf)))) (.node (151490, true, 559) (.node (147561, true, 620) (.node (147442, true, 413) (.node (146121, true, 520) .leaf .leaf) (.node (147561, true, 248) .leaf .leaf)) (.node (150476, true, 463) (.node (147799, true, 621) .leaf .leaf) (.node (150777, true, 376) .leaf .leaf))) (.node (155590, true, 651) (.node (152647, true, 741) (.node (152303, true, 562) .leaf .leaf) (.node (152853, true, 742) .leaf .leaf)) (.node (156862, true, 601) (.node (156601, true, 600) .leaf .leaf) (.node (158033, true, 581) .leaf .leaf))))) (.node (170089, true, 456) (.node (164437, true, 386) (.node (160449, true, 368) (.node (159516, true, 305) (.node (159291, true, 170) .leaf .leaf) (.node (160213, true, 507) .leaf .leaf)) (.node (163528, true, 599) (.node (160449, true, 736) .leaf .leaf) (.node (164153, true, 578) .leaf .leaf))) (.node (166269, true, 844) (.node (164611, true, 558) (.node (164437, true, 579) .leaf .leaf) (.node (166269, true, 422) .leaf .leaf)) (.node (168511, true, 615) (.node (167641, true, 264) .leaf .leaf) (.node (169321, true, 498) .leaf .leaf)))) (.node (187323, true, 458) (.node (183394, true, 639) (.node (181761, true, 568) (.node (171913, true, 348) .leaf .leaf) (.node (182929, true, 592) .leaf .leaf)) (.node (185420, true, 839) (.node (184776, true, 389) .leaf .leaf) (.node (187061, true, 940) .leaf .leaf))) (.node (193117, true, 363) (.node (190213, true, 242) (.node (187558, true, 303) .leaf .leaf) (.node (191233, true, 664) .leaf .leaf)) (.node (193117, true, 726) (.node (193117, true, 484) .leaf .leaf) .leaf))))) (.node (226462, true, 411) (.node (206909, true, 598) (.node (202405, true, 606) (.node (199024, true, 407) (.node (196795, true, 377) (.node (195805, true, 882) .leaf .leaf) (.node (196864, true, 633) .leaf .leaf)) (.node (201403, true, 603) (.node (200345, true, 316) .leaf .leaf) (.node (202405, true, 404) .leaf .leaf))) (.node (205321, true, 354) (.node (204361, true, 390) (.node (203097, true, 424) .leaf .leaf) (.node (205031, true, 707) .leaf .leaf)) (.node (205321, true, 708) (.node (205321, true, 472) .leaf .leaf) (.node (206909, true, 299) .leaf .leaf)))) (.node (216161, true, 965) (.node (210649, true, 786) (.node (210113, true, 784) (.node (210113, true, 448) .leaf .leaf) (.node (210649, true, 524) .leaf .leaf)) (.node (212528, true, 679) (.node (212066, true, 365) .leaf .leaf) (.node (216161, true, 772) .leaf .leaf))) (.node (224044, true, 391) (.node (219301, true, 425) (.node (218859, true, 697) .leaf .leaf) (.node (219301, true, 850) .leaf .leaf)) (.node (225940, true, 609) (.node (224235, true, 587) .leaf .leaf) .leaf)))) (.node (239611, true, 815) (.node (233245, true, 627) (.node (227206, true, 459) (.node (227116, true, 721) (.node (226481, true, 380) .leaf .leaf) (.node (227161, true, 631) .leaf .leaf)) (.node (231288, true, 893) (.node (227521, true, 632) .leaf .leaf) (.node (231490, true, 267) .leaf .leaf))) (.node (237655, true, 489) (.node (236456, true, 361) (.node (234651, true, 650) .leaf .leaf) (.node (236929, true, 617) .leaf .leaf)) (.node (238681, true, 918) (.node (238403, true, 398) .leaf .leaf) (.node (239137, true, 282) .leaf .leaf)))) (.node (250370, true, 761) (.node (246637, true, 403) (.node (242521, true, 564) (.node (240550, true, 443) .leaf .leaf) (.node (246467, true, 659) .leaf .leaf)) (.node (246773, true, 382) (.node (246637, true, 806) .leaf .leaf) (.node (250000, true, 501) .leaf .leaf))) (.node (257167, true, 471) (.node (256609, true, 396) (.node (253129, true, 796) .leaf .leaf) (.node (256609, true, 594) .leaf .leaf)) (.node (257440, true, 943) (.node (257167, true, 942) .leaf .leaf) .leaf)))))) (.node (351569, true, 602) (.node (291480, true, 667) (.node (272801, true, 341) (.node (263886, true, 445) (.node (259476, true, 485) (.node (258391, true, 783) (.node (258360, true, 239) .leaf .leaf) (.node (259051, true, 785) .leaf .leaf)) (.node (261262, true, 819) (.node (260162, true, 737) .leaf .leaf) (.node (261321, true, 695) .leaf .leaf))) (.node (271162, true, 913) (.node (265728, true, 319) (.node (265666, true, 597) .leaf .leaf) (.node (268002, true, 283) .leaf .leaf)) (.node (272161, true, 378) (.node (271441, true, 720) .leaf .leaf) (.node (272161, true, 486) .leaf .leaf)))) (.node (280419, true, 941) (.node (274561, true, 320) (.node (273121, true, 569) (.node (272801, true, 682) .leaf .leaf) (.node (273201, true, 683) .leaf .leaf)) (.node (277553, true, 836) (.node (274561, true, 960) .leaf .leaf) (.node (277985, true, 476) .leaf .leaf))) (.node (286381, true, 430) (.node (285213, true, 452) (.node (281597, true, 356) .leaf .leaf) (.node (286177, true, 542) .leaf .leaf)) (.node (286751, true, 925) (.node (286381, true, 860) .leaf .leaf) (.node (287617, true, 642) .leaf .leaf))))) (.node (328314, true, 577) (.node (310761, true, 340) (.node (299701, true, 999) (.node (297558, true, 487) (.node (294367, true, 691) .leaf .leaf) (.node (297921, true, 760) .leaf .leaf)) (.node (307633, true, 986) (.node (303585, true, 848) .leaf .leaf) (.node (310001, true, 400) .leaf .leaf))) (.node (322003, true, 534) (.node (314398, true, 543) (.node (311806, true, 369) .leaf .leaf) (.node (321322, true, 749) .leaf .leaf)) (.node (325900, true, 739) (.node (325349, true, 652) .leaf .leaf) (.node (327176, true, 575) .leaf .leaf)))) (.node (346501, true, 550) (.node (336953, true, 616) (.node (330865, true, 678) (.node (329785, true, 604) .leaf .leaf) (.node (336826, true, 499) .leaf .leaf)) (.node (343049, true, 626) (.node (342042, true, 917) .leaf .leaf) (.node (346501, true, 495) .leaf .leaf))) (.node (346711, true, 381) (.node (346501, true, 825) (.node (346501, true, 660) .leaf .leaf) (.node (346501, true, 990) .leaf .leaf)) (.node (348921, true, 610) (.node (346711, true, 762) .leaf .leaf) .leaf))))) (.node (404416, true, 645) (.node (380535, true, 539) (.node (365453, true, 433) (.node (360191, true, 362) (.node (354621, true, 595) (.node (352091, true, 685) .leaf .leaf) (.node (359986, true, 699) .leaf .leaf)) (.node (361211, true, 881) (.node (360481, true, 751) .leaf .leaf) (.node (364897, true, 724) .leaf .leaf))) (.node (370173, true, 517) (.node (365875, true, 867) (.node (365453, true, 866) .leaf .leaf) (.node (368630, true, 449) .leaf .leaf)) (.node (377713, true, 387) (.node (373181, true, 794) .leaf .leaf) (.node (380001, true, 950) .leaf .leaf)))) (.node (398671, true, 582) (.node (393241, true, 565) (.node (385435, true, 798) (.node (385207, true, 654) .leaf .leaf) (.node (392365, true, 756) .leaf .leaf)) (.node (395006, true, 515) (.node (393356, true, 521) .leaf .leaf) (.node (395242, true, 957) .leaf .leaf))) (.node (400305, true, 788) (.node (399736, true, 705) (.node (399736, true, 423) .leaf .leaf) (.node (400305, true, 394) .leaf .leaf)) (.node (404213, true, 727) (.node (400921, true, 771) .leaf .leaf) .leaf)))) (.node (432113, true, 478) (.node (416671, true, 817) (.node (410931, true, 754) (.node (409795, true, 887) (.node (406264, true, 429) .leaf .leaf) (.node (410411, true, 533) .leaf .leaf)) (.node (413673, true, 712) (.node (411341, true, 655) .leaf .leaf) (.node (415933, true, 548) .leaf .leaf))) (.node (426817, true, 513) (.node (417710, true, 677) (.node (416846, true, 689) .leaf .leaf) (.node (421839, true, 646) .leaf .leaf)) (.node (429396, true, 547) (.node (429313, true, 768) .leaf .leaf) (.node (430757, true, 953) .leaf .leaf)))) (.node (439521, true, 820) (.node (433569, true, 544) (.node (432667, true, 774) (.node (432113, true, 956) .leaf .leaf) (.node (433469, true, 959) .leaf .leaf)) (.node (437635, true, 593) (.node (435736, true, 421) .leaf .leaf) (.node (439521, true, 410) .leaf .leaf))) (.node (443521, true, 792) (.node (440593, true, 822) (.node (440057, true, 821) .leaf .leaf) (.node (442084, true, 447) .leaf .leaf)) (.node (446950, true, 937) (.node (445593, true, 763) .leaf .leaf) .leaf))))))) (.node (843601, true, 555) (.node (619557, true, 436) (.node (534294, true, 901) (.node (481441, true, 590) (.node (458701, true, 834) (.node (458377, true, 426) (.node (451828, true, 823) (.node (450976, true, 859) .leaf .leaf) (.node (457171, true, 933) .leaf .leaf)) (.node (458701, true, 417) (.node (458377, true, 852) .leaf .leaf) (.node (458701, true, 556) .leaf .leaf))) (.node (469120, true, 753) (.node (467221, true, 780) (.node (466068, true, 973) .leaf .leaf) (.node (468902, true, 851) .leaf .leaf)) (.node (475883, true, 446) (.node (472701, true, 580) .leaf .leaf) (.node (480853, true, 703) .leaf .leaf)))) (.node (503977, true, 996) (.node (491065, true, 888) (.node (481453, true, 757) (.node (481441, true, 680) .leaf .leaf) (.node (491065, true, 444) .leaf .leaf)) (.node (502867, true, 307) (.node (502283, true, 869) .leaf .leaf) (.node (502867, true, 614) .leaf .leaf))) (.node (516143, true, 638) (.node (509536, true, 845) (.node (509221, true, 828) .leaf .leaf) (.node (511837, true, 884) .leaf .leaf)) (.node (531855, true, 862) (.node (523271, true, 710) .leaf .leaf) (.node (532837, true, 722) .leaf .leaf))))) (.node (598291, true, 462) (.node (571416, true, 745) (.node (549602, true, 871) (.node (544753, true, 936) (.node (536299, true, 791) .leaf .leaf) (.node (548483, true, 466) .leaf .leaf)) (.node (562269, true, 467) (.node (560088, true, 649) .leaf .leaf) (.node (564796, true, 693) .leaf .leaf))) (.node (580109, true, 898) (.node (579463, true, 897) (.node (574521, true, 530) .leaf .leaf) (.node (579736, true, 991) .leaf .leaf)) (.node (593921, true, 512) (.node (589139, true, 878) .leaf .leaf) (.node (593921, true, 640) .leaf .leaf)))) (.node (613079, true, 634) (.node (601942, true, 849) (.node (599425, true, 672) (.node (598753, true, 891) .leaf .leaf) (.node (600122, true, 571) .leaf .leaf)) (.node (608686, true, 465) (.node (606061, true, 420) .leaf .leaf) (.node (611721, true, 746) .leaf .leaf))) (.node (617059, true, 586) (.node (614151, true, 865) (.node (613409, true, 928) .leaf .leaf) (.node (615021, true, 644) .leaf .leaf)) (.node (618493, true, 777) (.node (618429, true, 886) .leaf .leaf) .leaf))))) (.node (697190, true, 841) (.node (674689, true, 896) (.node (637433, true, 731) (.node (624970, true, 879) (.node (621415, true, 474) (.node (619753, true, 744) .leaf .leaf) (.node (624226, true, 525) .leaf .leaf)) (.node (630870, true, 829) (.node (628831, true, 765) .leaf .leaf) (.node (631396, true, 405) .leaf .leaf))) (.node (647437, true, 993) (.node (646785, true, 992) (.node (637561, true, 504) .leaf .leaf) (.node (647437, true, 331) .leaf .leaf)) (.node (659679, true, 661) (.node (652277, true, 716) .leaf .leaf) (.node (664441, true, 980) .leaf .leaf)))) (.node (689626, true, 613) (.node (682223, true, 526) (.node (675451, true, 855) (.node (675451, true, 570) .leaf .leaf) (.node (678069, true, 566) .leaf .leaf)) (.node (689038, true, 961) (.node (682307, true, 778) .leaf .leaf) (.node (689225, true, 808) .leaf .leaf))) (.node (694408, true, 769) (.node (692209, true, 528) (.node (691606, true, 981) .leaf .leaf) (.node (693016, true, 983) .leaf .leaf)) (.node (697151, true, 955) (.node (696421, true, 954) .leaf .leaf) .leaf)))) (.node (780175, true, 801) (.node (740166, true, 827) (.node (726841, true, 673) (.node (700961, true, 674) (.node (699825, true, 764) .leaf .leaf) (.node (708566, true, 715) .leaf .leaf)) (.node (732545, true, 776) (.node (731601, true, 775) .leaf .leaf) (.node (740129, true, 916) .leaf .leaf))) (.node (750385, true, 972) (.node (745585, true, 951) (.node (742474, true, 963) .leaf .leaf) (.node (749049, true, 872) .leaf .leaf)) (.node (762961, true, 510) (.node (762193, true, 711) .leaf .leaf) (.node (762961, true, 816) .leaf .leaf)))) (.node (814734, true, 929) (.node (795114, true, 451) (.node (787745, true, 412) (.node (781873, true, 728) .leaf .leaf) (.node (792751, true, 755) .leaf .leaf)) (.node (805807, true, 503) (.node (795520, true, 563) .leaf .leaf) (.node (813951, true, 730) .leaf .leaf))) (.node (835347, true, 622) (.node (828833, true, 944) (.node (818801, true, 920) .leaf .leaf) (.node (832429, true, 684) .leaf .leaf)) (.node (841521, true, 536) (.node (839931, true, 455) .leaf .leaf) .leaf)))))) (.node (1446355, true, 883) (.node (1040897, true, 608) (.node (941815, true, 978) (.node (888042, true, 607) (.node (857999, true, 842) (.node (847995, true, 833) (.node (844403, true, 611) .leaf .leaf) (.node (856717, true, 987) .leaf .leaf)) (.node (868396, true, 831) (.node (862401, true, 770) .leaf .leaf) (.node (868555, true, 657) .leaf .leaf))) (.node (920251, true, 750) (.node (903916, true, 795) (.node (898102, true, 837) .leaf .leaf) (.node (905465, true, 874) .leaf .leaf)) (.node (930111, true, 662) (.node (925302, true, 653) .leaf .leaf) (.node (940693, true, 554) .leaf .leaf)))) (.node (976931, true, 926) (.node (963265, true, 696) (.node (961273, true, 676) (.node (947031, true, 830) .leaf .leaf) (.node (962186, true, 743) .leaf .leaf)) (.node (970190, true, 979) (.node (966876, true, 875) .leaf .leaf) (.node (970429, true, 804) .leaf .leaf))) (.node (1025113, true, 968) (.node (996334, true, 767) (.node (985969, true, 668) .leaf .leaf) (.node (1002639, true, 787) .leaf .leaf)) (.node (1034437, true, 494) (.node (1025641, true, 924) .leaf .leaf) (.node (1034437, true, 988) .leaf .leaf))))) (.node (1211729, true, 868) (.node (1120758, true, 733) (.node (1097521, true, 807) (.node (1081551, true, 970) (.node (1059101, true, 890) .leaf .leaf) (.node (1096011, true, 863) .leaf .leaf)) (.node (1115569, true, 976) (.node (1098356, true, 535) .leaf .leaf) (.node (1116697, true, 966) .leaf .leaf))) (.node (1155017, true, 706) (.node (1150971, true, 643) (.node (1150631, true, 835) .leaf .leaf) (.node (1154873, true, 964) .leaf .leaf)) (.node (1178530, true, 781) (.node (1160875, true, 858) .leaf .leaf) (.node (1187077, true, 748) .leaf .leaf)))) (.node (1344801, true, 800) (.node (1279801, true, 948) (.node (1267188, true, 997) (.node (1241193, true, 904) .leaf .leaf) (.node (1277333, true, 532) .leaf .leaf)) (.node (1325945, true, 856) (.node (1292321, true, 985) .leaf .leaf) (.node (1336217, true, 892) .leaf .leaf))) (.node (1376343, true, 857) (.node (1358524, true, 557) (.node (1345555, true, 826) .leaf .leaf) (.node (1365913, true, 732) .leaf .leaf)) (.node (1399294, true, 931) (.node (1389613, true, 994) .leaf .leaf) .leaf))))) (.node (2109205, true, 738) (.node (1726017, true, 596) (.node (1550521, true, 885) (.node (1505391, true, 895) (.node (1494877, true, 694) (.node (1452628, true, 803) .leaf .leaf) (.node (1496947, true, 814) .leaf .leaf)) (.node (1533194, true, 947) (.node (1518067, true, 902) .leaf .leaf) (.node (1544392, true, 909) .leaf .leaf))) (.node (1665161, true, 665) (.node (1635606, true, 877) (.node (1555569, true, 952) .leaf .leaf) (.node (1655063, true, 641) .leaf .leaf)) (.node (1672716, true, 935) (.node (1667986, true, 919) .leaf .leaf) (.node (1716917, true, 779) .leaf .leaf)))) (.node (1964691, true, 910) (.node (1849474, true, 729) (.node (1772421, true, 802) (.node (1734965, true, 946) .leaf .leaf) (.node (1848439, true, 618) .leaf .leaf)) (.node (1904014, true, 873) (.node (1882657, true, 864) .leaf .leaf) (.node (1942282, true, 759) .leaf .leaf))) (.node (2073405, true, 713) (.node (2015917, true, 932) (.node (1988351, true, 805) .leaf .leaf) (.node (2057007, true, 698) .leaf .leaf)) (.node (2102435, true, 934) (.node (2086309, true, 974) .leaf .leaf) .leaf)))) (.node (2759681, true, 880) (.node (2246131, true, 846) (.node (2164351, true, 921) (.node (2142841, true, 840) (.node (2112767, true, 998) .leaf .leaf) (.node (2154477, true, 967) .leaf .leaf)) (.node (2237617, true, 758) (.node (2178056, true, 995) .leaf .leaf) (.node (2238511, true, 870) .leaf .leaf))) (.node (2477993, true, 971) (.node (2370340, true, 927) (.node (2305936, true, 899) .leaf .leaf) (.node (2437045, true, 894) .leaf .leaf)) (.node (2609272, true, 747) (.node (2571401, true, 989) .leaf .leaf) (.node (2755981, true, 915) .leaf .leaf)))) (.node (3429145, true, 982) (.node (2971774, true, 903) (.node (2799361, true, 810) (.node (2771923, true, 717) .leaf .leaf) (.node (2938187, true, 958) .leaf .leaf)) (.node (3079798, true, 861) (.node (3078811, true, 945) .leaf .leaf) (.node (3374041, true, 930) .leaf .leaf))) (.node (3928833, true, 824) (.node (3633409, true, 912) (.node (3572753, true, 752) .leaf .leaf) (.node (3883576, true, 977) .leaf .leaf)) (.node (6253321, true, 984) (.node (5085001, true, 1000) .leaf .leaf) .leaf))))))))))

set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem evTree_eq_flatten : evTree.toListAcc [] = segEvsList.flatten := rfl

private theorem evTree_mem_holds {e : Ev} (h : evTree.mem e = true) : EvHolds e := by
  have hmem : e ∈ segEvsList.flatten := by
    rw [← evTree_eq_flatten]
    exact EvTree.mem_toList_of_mem h
  obtain ⟨L, hL, hev⟩ := List.mem_flatten.mp hmem
  exact all_seg_evs_hold L hL e hev

set_option maxRecDepth 16000 in
private def witKs : List ℕ := [1, 2, 2, 2, 6, 11, 11, 7, 3, 3, 3, 8, 13, 13, 8, 14, 14, 14, 33, 33, 9, 15, 9, 4, 4, 42, 22, 22, 43, 4, 36, 99, 10, 10, 10, 10, 38, 38, 38, 38, 31, 24, 17, 17, 17, 62, 24, 194, 55, 80, 11, 40, 11, 11, 11, 11, 11, 57, 11, 11, 33, 18, 18, 83, 164, 5, 5, 5, 156, 5, 5, 5, 42, 19, 76, 19, 103, 19, 207, 19, 104, 51, 160, 12, 19, 19, 27, 35, 78, 12, 12, 134, 12, 12, 61, 97, 70, 70, 44, 70, 174, 214, 53, 20, 195, 98, 308, 156, 20, 28, 166, 99, 137, 471, 342, 259, 72, 218, 81, 54, 63, 159, 302, 37, 110, 37, 120, 150, 82, 82, 82, 273, 73, 55, 73, 306, 151, 181, 83, 13, 13, 202, 528, 182, 172, 21, 21, 266, 485, 38, 56, 419, 47, 84, 38, 75, 84, 205, 94, 174, 355, 104, 269, 104, 124, 134, 66, 6, 217, 937, 217, 228, 145, 95, 632, 115, 261, 39, 337, 6, 156, 6, 106, 67, 273, 6, 6, 6, 6, 96, 96, 453, 533, 318, 77, 58, 22, 22, 22, 127, 254, 87, 107, 107, 479, 354, 190, 68, 49, 266, 31, 49, 191, 191, 367, 78, 323, 323, 14, 14, 14, 224, 224, 160, 108, 313, 192, 313, 171, 171, 291, 370, 269, 50, 140, 109, 69, 215, 1081, 394, 534, 786, 349, 194, 194, 151, 271, 595, 120, 216, 110, 294, 362, 60, 455, 561, 152, 41, 41, 41, 23, 41, 23, 635, 23, 163, 867, 364, 446, 90, 153, 153, 353, 517, 153, 153, 459, 164, 175, 132, 483, 848, 947, 101, 355, 264, 321, 91, 91, 344, 321, 154, 438, 112, 187, 133, 415, 415, 692, 81, 102, 243, 619, 277, 523, 323, 1638, 42, 42, 405, 42, 382, 417, 42, 222, 634, 188, 92, 833, 858, 313, 395, 348, 52, 245, 245, 124, 52, 268, 62, 1956, 223, 178, 33, 408, 33, 33, 146, 146, 914, 800, 157, 327, 114, 114, 114, 374, 494, 168, 316, 24, 202, 24, 580, 125, 791, 202, 305, 180, 147, 655, 995, 532, 169, 581, 53, 158, 436, 845, 158, 53, 73, 43, 192, 260, 401, 522, 720, 307, 596, 910, 646, 249, 249, 331, 426, 976, 159, 475, 524, 573, 84, 355, 1016, 84, 648, 285, 599, 216, 775, 216, 127, 612, 501, 1559, 74, 489, 321, 74, 1072, 551, 1912, 357, 95, 95, 34, 1100, 275, 322, 1443, 1035, 394, 945, 479, 516, 1076, 64, 161, 947, 666, 150, 117, 844, 195, 335, 1421, 7, 7, 7, 7, 7, 7, 543, 1106, 593, 1067, 989, 469, 821, 54, 1763, 631, 162, 96, 1846, 373, 151, 409, 495, 107, 118, 1295, 325, 185, 1309, 1177, 1204, 25, 25, 129, 546, 435, 290, 1311, 255, 584, 86, 904, 86, 197, 232, 267, 279, 399, 535, 560, 611, 97, 486, 97, 141, 97, 97, 2094, 700, 907, 130, 340, 675, 108, 499, 55, 1602, 1265, 280, 280, 316, 280, 55, 1496, 55, 1160, 832, 76, 767, 76, 716, 76, 76, 281, 755, 305, 45, 402, 1189, 1297, 176, 1311, 16, 1084, 87, 2401, 770, 603, 2053, 1570, 223, 223, 706, 45, 98, 528, 579, 797, 188, 188, 785, 759, 235, 630, 154, 247, 109, 1698, 1520, 825, 2439, 295, 271, 66, 66, 271, 1413, 430, 696, 1198, 344, 320, 480, 1185, 1051, 132, 201, 201, 569, 166, 569, 284, 284, 815, 272, 685, 77, 77, 155, 1053, 382, 56, 225, 816, 88, 309, 738, 432, 596, 2896, 445, 346, 273, 261, 261, 584, 334, 546, 99, 334, 1463, 1712, 371, 572, 1382, 214, 1125, 819, 274, 547, 384, 2991, 226, 238, 238, 1343, 191, 191, 156, 548, 372, 122, 111, 111, 360, 360, 311, 967, 203, 46, 203, 809, 287, 928, 2582, 448, 1790, 955, 627, 653, 100, 26, 863, 361, 239, 499, 1417, 589, 628, 26, 1322, 134, 374, 525, 998, 1405, 204, 288, 2504, 89, 437, 1476, 204, 204, 204, 892, 1080, 1040, 36, 1422, 617, 488, 313, 708, 123, 400, 400, 1217, 514, 181, 57, 57, 605, 57, 426, 57, 815, 2154, 376, 1384, 314, 2947, 515, 158, 101, 101, 684, 101, 567, 1636, 290, 290, 68, 737, 1072, 581, 2908, 101, 991, 911, 3866, 90, 90, 377, 315, 738, 182, 504, 182, 266, 556, 1074, 2537, 1115, 872, 1866, 1529, 79, 79, 218, 353, 2858, 441, 79, 206, 206, 1295, 833, 767, 820, 3493, 1587, 429, 1227, 480, 4751, 623, 545, 1050, 519, 636, 2952, 2559, 392, 329, 455, 584, 916, 822, 183, 1299, 559, 903, 1120, 520, 280, 148, 559, 944, 944, 796, 877, 2204, 599, 1509, 330, 330, 268, 330, 268, 1274, 508, 125, 125, 678, 560, 125, 470, 1137, 318, 91, 483, 91, 1681, 974, 2210, 1809, 1207, 2470, 306, 1360, 853, 80, 3456, 137, 37, 69, 1839, 294, 935, 510, 37, 319, 536, 536, 536, 549, 4768, 420, 1629, 895, 615, 761, 1141, 1045, 17, 1018, 550, 1378, 332, 1073, 161, 221, 2551, 829, 1019, 161, 197, 603, 2655, 103, 358, 709, 258, 551, 538, 103, 103, 790, 1549, 1606, 1353, 525, 333, 3577, 617, 1270, 2179, 710, 422, 422, 1396, 578, 2573, 631, 859, 2181, 1036, 1105, 92, 1865, 671, 711, 3136, 410, 222, 1638, 579, 1752, 698, 462, 553, 150, 1190, 672, 1498, 259, 2726, 1682, 753, 646, 646, 2565, 27, 593, 1683, 3291, 1373, 81, 81, 48, 48, 1699, 2159, 48, 3984, 297, 127, 3012, 808, 373, 260, 1815, 890, 2350, 59, 70, 1110, 310, 1055, 2557, 661, 877, 3628, 1503, 2163, 490, 2251, 1789, 582, 477, 104, 139, 199, 298, 273, 273, 878, 3258, 1834, 1619, 1350, 151, 400, 784, 1634, 452, 730, 730, 452, 413, 3067, 452, 286, 717, 116, 771, 1198, 224, 1156, 2228, 1059, 116, 1115, 2552, 772, 479, 2142, 93, 1143, 3975, 963, 991, 678, 705, 3492, 705, 6355, 1312, 312, 868, 1047, 2600, 350, 585, 652, 652, 1398, 2189, 506, 1271, 2117, 300, 5085]

private def checkWits (n : ℕ) : List ℕ → Bool
  | [] => n == 1001
  | k :: ks =>
    decide (0 < k) &&
    evTree.mem (k + 1, false, n) &&
    evTree.mem (k * n + 1, true, n) &&
    checkWits (n + 1) ks

set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem checkWits_ok : checkWits 1 witKs = true := rfl

private theorem checkWits_sound (n0 : ℕ) (ks : List ℕ) (h : checkWits n0 ks = true) :
    ∀ n, n0 ≤ n → n < 1001 →
      ∃ k, 0 < k ∧ EvHolds (k + 1, false, n) ∧ EvHolds (k * n + 1, true, n) := by
  induction ks generalizing n0 with
  | nil =>
    simp only [checkWits, beq_iff_eq] at h
    intro n hge hlt; omega
  | cons k ks ih =>
    simp only [checkWits, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hk0, hm1⟩, hm2⟩, hrest⟩
    intro n hge hlt
    by_cases heq : n = n0
    · subst heq
      exact ⟨k, hk0, evTree_mem_holds hm1, evTree_mem_holds hm2⟩
    · exact ih (n0 + 1) hrest n (by omega) hlt

private theorem lt_nth_prime_of_primeCounting_lt {k n : ℕ} (hn : 0 < n)
    (h : Nat.primeCounting k < n) : k < Nat.nth Nat.Prime (n - 1) := by
  by_contra hle
  push Not at hle
  have hmono : Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) ≤ Nat.primeCounting k :=
    Nat.monotone_primeCounting hle
  have hcount : Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) = n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
      Nat.count_nth_of_infinite Nat.infinite_setOf_prime,
      if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _)]
    omega
  omega

private theorem core_exists (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 1000) :
    ∃ k : ℕ, 0 < k ∧ k < Nat.nth Nat.Prime (n - 1) ∧ n ∣ Nat.primeCounting (k * n) := by
  obtain ⟨k, hk0, hev1, hev2⟩ := checkWits_sound 1 witKs checkWits_ok n (by omega) (by omega)
  simp only [EvHolds, Bool.false_eq_true, ↓reduceIte] at hev1 hev2
  refine ⟨k, hk0, ?_, ?_⟩
  · exact lt_nth_prime_of_primeCounting_lt hn0 (by simpa [Nat.primeCounting] using hev1)
  · simpa [Nat.primeCounting] using hev2

end OMA

theorem OMA.solution : OMA.R_oeis_a237597_R1.H1 := by
  intro n hn0 hn
  obtain ⟨k, hk0, hkp, hdvd⟩ := OMA.core_exists n hn0 hn
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0, hkp⟩, hdvd⟩⟩

