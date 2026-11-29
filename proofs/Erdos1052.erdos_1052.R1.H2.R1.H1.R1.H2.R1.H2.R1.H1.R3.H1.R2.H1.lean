import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2

/-!
# Finite collision certificates for primes in (420, 5200]

For every prime q in (420, 5200], we construct 0 < j <= 58 and x, y with
x % 3 = 2, y % 3 = 2, ¬ 5 ∣ x, ¬ 5 ∣ y, and x * y ∣ 2 ^ (2 * q ^ j) + 1.

Since v_5(4^k + 1) = 1 and ((4^k + 1) / 5) % 3 = 1 for every odd k not divisible
by 5, a single divisor x of 4^k + 1 with x % 3 = 2 and ¬ 5 ∣ x automatically yields
the complementary divisor y = ((4^k + 1) / 5) / x with y % 3 = 2 and ¬ 5 ∣ y.
For q % 8 in {5, 7}, the Aurifeuillean factorization at j = 1 gives x directly.
For the 304 primes with q % 8 in {1, 3}, we verify explicit (j, x) witnesses via
binary modular exponentiation.
-/

namespace R3H1R2H1

private theorem four_pow_odd_add_one_mod25 :
    ∀ m : ℕ, (4 ^ (2 * m + 1) + 1) % 25 = (5 * (2 * m + 1)) % 25
  | 0 => by decide
  | m + 1 => by
    have ih := four_pow_odd_add_one_mod25 m
    have hstep : 4 ^ (2 * (m + 1) + 1) + 1 + 15 = 16 * (4 ^ (2 * m + 1) + 1) := by
      have : 4 ^ (2 * (m + 1) + 1) = 16 * 4 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring
      omega
    have hmod := congrArg (· % 25) hstep
    rw [Nat.add_mod, Nat.mul_mod, ih] at hmod
    omega

private theorem four_pow_add_one_mod3 : ∀ k : ℕ, (4 ^ k + 1) % 3 = 2
  | 0 => by decide
  | k + 1 => by
    have ih := four_pow_add_one_mod3 k
    have hstep : 4 ^ (k + 1) + 1 + 3 = 4 * (4 ^ k + 1) := by rw [pow_succ]; ring
    have hmod := congrArg (· % 3) hstep
    rw [Nat.add_mod, Nat.mul_mod, ih] at hmod
    omega

private theorem two_pow_mod3 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_mod3 n
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem two_pow_mod5 :
    ∀ n : ℕ, 2 ^ n % 5 = if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 3
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_mod5 n
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem exists_pair_of_single_dvd {k x : ℕ}
    (hk2 : k % 2 = 1) (hk5 : ¬ 5 ∣ k) (hx3 : x % 3 = 2) (hx5 : ¬ 5 ∣ x)
    (hxdvd : x ∣ 2 ^ (2 * k) + 1) :
    ∃ y : ℕ, y % 3 = 2 ∧ ¬ 5 ∣ y ∧ x * y ∣ 2 ^ (2 * k) + 1 := by
  have h2k : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have hm25 : (4 ^ k + 1) % 25 = (5 * k) % 25 := by
    have hk' : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hk']
    conv_rhs => rw [hk']
    exact four_pow_odd_add_one_mod25 (k / 2)
  have h5dvd : 5 ∣ 4 ^ k + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 := Nat.mod_mod_of_dvd (4 ^ k + 1) (by decide : 5 ∣ 25)
    have h2 := Nat.mod_mod_of_dvd (5 * k) (by decide : 5 ∣ 25)
    rw [← h1, hm25, h2]
    omega
  have h25ndvd : ¬ 25 ∣ 4 ^ k + 1 := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rw [hm25] at h0
    exact hk5 (Nat.dvd_of_mod_eq_zero (by omega))
  set M := (4 ^ k + 1) / 5
  have hM : 5 * M = 4 ^ k + 1 := Nat.mul_div_cancel' h5dvd
  have hM5 : ¬ 5 ∣ M := by
    rintro ⟨t, ht⟩
    exact h25ndvd ⟨t, by linarith⟩
  have hM3 : M % 3 = 1 := by
    have h3 := four_pow_add_one_mod3 k
    rw [← hM] at h3
    omega
  have hcop : Nat.Coprime x 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr hx5).symm
  have hxM : x ∣ M := hcop.dvd_of_dvd_mul_left (by rw [hM, ← h2k]; exact hxdvd)
  obtain ⟨y, hy⟩ := hxM
  refine ⟨y, ?_, ?_, ?_⟩
  · have hmy := congrArg (· % 3) hy
    rw [Nat.mul_mod, hx3, hM3] at hmy
    omega
  · intro h5y
    exact hM5 (hy ▸ dvd_mul_of_dvd_right h5y x)
  · rw [h2k, ← hM, hy]
    exact dvd_mul_left (x * y) 5

private theorem solve_mod8_5_7 {q : ℕ} (hq : q.Prime) (hqlo : 420 < q)
    (h8 : q % 8 = 5 ∨ q % 8 = 7) :
    ∃ j x y : ℕ, 0 < j ∧ j ≤ 58 ∧ x % 3 = 2 ∧ y % 3 = 2 ∧
      ¬ 5 ∣ x ∧ ¬ 5 ∣ y ∧ x * y ∣ 2 ^ (2 * q ^ j) + 1 := by
  have hq2 : q % 2 = 1 := by omega
  have hq5 : ¬ 5 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp h
    omega
  set t := (q + 1) / 2
  have ht2 : 2 * t = q + 1 := by omega
  have h2t_le : 2 ^ t ≤ 2 ^ q + 1 :=
    (Nat.pow_le_pow_right (by decide) (by omega : t ≤ q)).trans (Nat.le_succ _)
  have hfact : (2 ^ q + 1 - 2 ^ t) * (2 ^ q + 1 + 2 ^ t) = 2 ^ (2 * q) + 1 := by
    zify [h2t_le]
    have hsq1 : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ q := by
      rw [← pow_mul, mul_comm t 2, ht2, pow_succ, mul_comm]
    have hsq2 : ((2 : ℤ) ^ q) ^ 2 = (2 : ℤ) ^ (2 * q) := by
      rw [← pow_mul, mul_comm]
    linear_combination -hsq1 + hsq2
  have h2q3 : 2 ^ q % 3 = 2 := by rw [two_pow_mod3]; simp [hq2]
  rcases h8 with h5 | h7
  · set x := 2 ^ q + 1 + 2 ^ t
    have ht_odd : t % 2 = 1 := by omega
    have h2t3 : 2 ^ t % 3 = 2 := by rw [two_pow_mod3]; simp [ht_odd]
    have hx3 : x % 3 = 2 := by
      change (2 ^ q + 1 + 2 ^ t) % 3 = 2
      omega
    have h2q5 : 2 ^ q % 5 = 2 := by
      rw [two_pow_mod5]; simp [show q % 4 = 1 by omega]
    have h2t5 : 2 ^ t % 5 = 3 := by
      rw [two_pow_mod5]; simp [show t % 4 = 3 by omega]
    have hx5 : ¬ 5 ∣ x := by
      intro h
      have := Nat.mod_eq_zero_of_dvd h
      change (2 ^ q + 1 + 2 ^ t) % 5 = 0 at this
      omega
    have hxdvd : x ∣ 2 ^ (2 * q) + 1 := ⟨2 ^ q + 1 - 2 ^ t, by rw [← hfact, mul_comm]⟩
    obtain ⟨y, hy3, hy5, hxy⟩ := exists_pair_of_single_dvd hq2 hq5 hx3 hx5 hxdvd
    exact ⟨1, x, y, by decide, by decide, hx3, hy3, hx5, hy5, by simpa [pow_one] using hxy⟩
  · set x := 2 ^ q + 1 - 2 ^ t
    have hsum : x + 2 ^ t = 2 ^ q + 1 := Nat.sub_add_cancel h2t_le
    have ht_even : t % 2 = 0 := by omega
    have h2t3 : 2 ^ t % 3 = 1 := by rw [two_pow_mod3]; simp [ht_even]
    have hx3 : x % 3 = 2 := by
      have hm := congrArg (· % 3) hsum
      omega
    have h2q5 : 2 ^ q % 5 = 3 := by
      rw [two_pow_mod5]; simp [show q % 4 = 3 by omega]
    have h2t5 : 2 ^ t % 5 = 1 := by
      rw [two_pow_mod5]; simp [show t % 4 = 0 by omega]
    have hx5 : ¬ 5 ∣ x := by
      intro h
      have h0 := Nat.mod_eq_zero_of_dvd h
      have hm := congrArg (· % 5) hsum
      omega
    have hxdvd : x ∣ 2 ^ (2 * q) + 1 := ⟨2 ^ q + 1 + 2 ^ t, hfact.symm⟩
    obtain ⟨y, hy3, hy5, hxy⟩ := exists_pair_of_single_dvd hq2 hq5 hx3 hx5 hxdvd
    exact ⟨1, x, y, by decide, by decide, hx3, hy3, hx5, hy5, by simpa [pow_one] using hxy⟩

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 0 then half else (half * (a % m)) % m

private theorem powModFuel_spec :
    ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, h => by
    have he : e = 0 := by omega
    subst he; simp [powModFuel]
  | fuel + 1, a, e, m, h => by
    unfold powModFuel
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      dsimp only
      rw [powModFuel_spec fuel ((a * a) % m) (e / 2) m hlt, ← Nat.pow_mod, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      dsimp only
      rw [powModFuel_spec fuel ((a * a) % m) (e / 2) m hlt, ← Nat.pow_mod, ← sq, ← pow_mul, ← Nat.mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def pow2Iter (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 4 % m
  | j + 1, m => powModFuel 14 (pow2Iter q j m) q m

private theorem pow2Iter_spec {q : ℕ} (hq : q < 2 ^ 14) :
    ∀ (j m : ℕ), pow2Iter q j m = 2 ^ (2 * q ^ j) % m
  | 0, m => by simp [pow2Iter]
  | j + 1, m => by
    simp only [pow2Iter]
    rw [powModFuel_spec 14 _ q m hq, pow2Iter_spec hq j m, ← Nat.pow_mod, ← pow_mul, mul_assoc, ← pow_succ]

private def checkCert (q j x : ℕ) : Bool :=
  decide (0 < j ∧ j ≤ 58 ∧ x % 3 = 2 ∧ x % 5 ≠ 0 ∧ 1 < x ∧ pow2Iter q j x = x - 1)

private theorem checkCert_sound {q j x : ℕ} (hq : q.Prime) (hqlo : 420 < q) (hqhi : q ≤ 5200)
    (hc : checkCert q j x = true) :
    ∃ j' x' y : ℕ, 0 < j' ∧ j' ≤ 58 ∧ x' % 3 = 2 ∧ y % 3 = 2 ∧
      ¬ 5 ∣ x' ∧ ¬ 5 ∣ y ∧ x' * y ∣ 2 ^ (2 * q ^ j') + 1 := by
  simp only [checkCert, decide_eq_true_eq] at hc
  obtain ⟨hj0, hj58, hx3, hx5m, hx1, hpow⟩ := hc
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hkj2 : q ^ j % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hq2).pow)
  have hq5 : ¬ 5 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp h
    omega
  have hkj5 : ¬ 5 ∣ q ^ j := fun h => hq5 (Nat.prime_five.dvd_of_dvd_pow h)
  have hx5 : ¬ 5 ∣ x := fun h => hx5m (Nat.mod_eq_zero_of_dvd h)
  have hxdvd : x ∣ 2 ^ (2 * q ^ j) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hlt : q < 2 ^ 14 := by omega
    have hp := pow2Iter_spec hlt j x
    rw [hpow] at hp
    rw [Nat.add_mod, ← hp]
    have : x - 1 + 1 % x = x := by
      rw [Nat.mod_eq_of_lt hx1]; omega
    rw [this, Nat.mod_self]
  obtain ⟨y, hy3, hy5, hxy⟩ := exists_pair_of_single_dvd hkj2 hkj5 hx3 hx5 hxdvd
  exact ⟨j, x, y, hj0, hj58, hx3, hy3, hx5, hy5, hxy⟩

private def smallPrimes73 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def isPrime5200 (q : ℕ) : Bool :=
  decide (420 < q ∧ q ≤ 5200) && smallPrimes73.all (fun d => decide (q % d ≠ 0))

private theorem isPrime5200_of_prime {q : ℕ} (hq : q.Prime) (hlo : 420 < q) (hhi : q ≤ 5200) :
    isPrime5200 q = true := by
  simp only [isPrime5200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hlo, hhi⟩, fun d hd h0 => ?_⟩
  have hd_lt : d < 73 := by
    fin_cases hd <;> decide
  have hd_gt1 : 1 < d := by
    fin_cases hd <;> decide
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
  rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def certs_0 : List (ℕ × ℕ × ℕ) :=
  [(433,1,1733),(443,2,17269913),(449,1,3593),(457,9,3477809519950792697070629),(467,5,444236663342141),(491,1,3929),(499,1,1997),(521,1,16673),(523,1,8369),(547,2,1196837),(563,1,51797),(569,1,257189),(571,2,32604101),(577,1,2309),(587,2,1378277),(593,3,16682228561),(601,4,3653052547229),(617,1,86381),(619,1,2477),(641,2,105185537),(643,3,160572015029),(659,1,5273),(673,1,2693),(683,2,1865957),(691,1,11057),(739,1,2957),(761,1,1567661),(769,2,16558109),(787,1,14121929),(809,1,6473),(811,1,5336381),(827,1,36389),(857,6,1584692209391683397),(859,4,191652866296673),(881,1,292493),(883,1,3533),(907,5,2455253996485229),(929,1,7433),(937,1,802073),(947,1,189401),(953,2,515862713),(971,1,19421),(977,5,7121357782149257),(1009,3,361589792609),(1019,2,2533600841),(1033,1,4133),(1049,1,4640777),(1051,1,92489),(1091,3,150637202237),(1097,1,114089),(1123,1,4493),(1129,1,4517),(1153,4,3379131689105273),(1163,1,37217),(1171,2,219398561),(1187,1,9497),(1193,3,33958721141),(1201,1,2786321),(1217,10,28507935900808110673319874657797),(1249,1,529577),(1259,1,28277141),(1283,31,18118253619153101964901916320199594577514990397423034698324856640891066182978849228227523835554137),(1289,1,10313),(1291,5,530753573288142749),(1297,1,5189),(1307,1,684869),(1321,2,153563609),(1361,1,157877),(1409,1,11273),(1427,1,713501),(1433,8,3312986567046744876517774308557),(1451,1,133493),(1459,15,1155817776740545539608356139895776390724705935597),(1481,1,3424073),(1483,2,87971561),(1489,1,59561),(1499,4,1898429073744377),(1523,2,9278117),(1531,3,272733926117),(1553,2,9647237)]

set_option maxHeartbeats 8000000 in
private theorem ok_certs_0 : certs_0.all (fun t => checkCert t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private def certs_1 : List (ℕ × ℕ × ℕ) :=
  [(1571,1,691241),(1579,1,6317),(1601,1,12809),(1609,1,5702297),(1619,1,12953),(1627,1,45557),(1657,1,26513),(1667,2,11115557),(1697,1,13577),(1699,1,67961),(1721,1,96377),(1723,2,11874917),(1747,1,27953),(1753,1,7013),(1777,1,7109),(1787,2,1430629313),(1801,3,233669016041),(1811,1,14489),(1867,2,13942757),(1873,2,14032517),(1889,1,30979601),(1907,3,138701792861),(1913,2,14638277),(1931,9,52259891014606247939548954647941),(1979,12,187651860270628714011024605397977228297333),(1987,1,7949),(1993,1,1299437),(2003,2,16048037),(2011,57,76439836526946352022550191822914826544107819025098371286585884977797726316504225241051205864306739657829222397247394248568640123459831918225993122747013779327373023352465631719969457396778349),(2017,1,8069),(2027,1,16217),(2081,1,41621),(2083,1,5082521),(2089,1,83561),(2099,1,92357),(2113,2,17859077),(2129,5,349919620094893193),(2131,1,33584561),(2137,1,1162529),(2153,6,2788831083309200242013),(2161,2,5006155313),(2179,2,2070145877),(2203,2,1591852553),(2243,1,71777),(2251,46,8613594095041835115679929787734242022789516144046587722651179329119022702974851537633072694383105735635675061185875975326631241768100699987427840819443812533),(2267,2,20557157),(2273,2,7872446898461),(2281,2,1019780357),(2297,58,46061816933227693313095814717483764230801396774852025820766963206552429554760774048344217647379874206333978915986700517903526767796976386267258449377967423634426153534399570259442158894499350813429),(2339,1,355529),(2347,1,628997),(2371,1,493169),(2377,1,237701),(2393,1,20464937),(2411,3,17098242087821),(2417,1,48341),(2441,3,290893042421),(2459,1,4150793),(2467,2,754675037),(2473,2,8244002693),(2521,4,4039163030448101),(2531,1,20249),(2539,1,101561),(2579,17,13236635650678393305181940092403500617021487494393374394835061),(2593,1,19115597),(2609,1,52181),(2617,1,73277),(2633,1,32059409),(2657,2,28238597),(2659,2,1640305193),(2683,1,10733),(2689,43,830926341555144947999966862663496512857861285708417857476940397231839279921183008765985633202596051755105225918046000567131761085485084542640132183321),(2699,4,7853680935921749),(2707,2,3722547293),(2713,1,10853),(2729,1,54581),(2731,1,305873),(2753,2,30316037),(2777,1,2288249),(2801,1,22409)]

set_option maxHeartbeats 8000000 in
private theorem ok_certs_1 : certs_1.all (fun t => checkCert t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private def certs_2 : List (ℕ × ℕ × ℕ) :=
  [(2803,1,11213),(2819,1,293177),(2833,1,45329),(2843,1,45021749),(2851,1,250889),(2857,1,1279937),(2897,5,48156451652751924653),(2939,1,199853),(2953,1,11813),(2963,23,566132348610552228061463910831976383039530836987952039076793776219554891979439577),(2969,1,23753),(2971,3,419592713777),(3001,1,48017),(3011,14,443030115925796806033558805551904302569009236301209),(3019,5,1003172357069164397),(3041,9,444813313015424762593771293219221),(3049,1,12197),(3067,1,12269),(3083,2,38019557),(3089,37,8059501478008201217783365727570071843615755283014920161425915258268113555389097954838194107835803583426453086139363323054261172035573),(3121,1,162293),(3137,1,25097),(3163,1,12653),(3169,1,126761),(3187,1,50993),(3203,1,9557753),(3209,2,18206300009),(3217,2,41396357),(3251,5,2905191965845130009),(3257,2,42432197),(3259,1,13037),(3299,1,26393),(3307,1,13229),(3313,1,6692261),(3323,2,44169317),(3329,2,6294712889),(3331,1,1252457),(3347,10,19759463390953464203380153044421397489),(3361,52,466249865751550044398947543561619383822971855826172671352909803698365353140116968554843190483200694695958327708381614140792302817070399029896347971483449339703220478216878745583397726917),(3371,1,2534993),(3433,2,47141957),(3449,4,10754404559491277),(3457,1,13829),(3467,1,27737),(3491,1,69821),(3499,1,13997),(3529,1,183509),(3539,1,2491457),(3547,1,18955169),(3571,2,1275204101),(3593,1,71861),(3617,2,2250222509),(3643,2,53085797),(3659,1,468353),(3673,5,2674019888338438373),(3691,1,103349),(3697,16,63327822142724482779654813126387881437397530586049889520693),(3739,1,14957),(3761,43,831547237483730594896586096994784164182177679738044352211304870567816544721089675487845241052827436846388522934582451514008227480970340643086560836692633113),(3769,1,15077),(3779,2,7597407413),(3793,1,15173),(3803,2,6826445849),(3833,1,20360897),(3851,1,30809),(3881,1,124193),(3889,1,108893),(3907,1,15629),(3923,1,4315301),(3929,1,181079753),(3931,1,298757),(3947,10,3670550937328181400954127272800772197),(4001,1,4113029),(4003,14,78158766527241940184031251251909851797645925310315072157),(4019,24,42891482454396536808874924208569173613794880825965667069830781779869714948087223827301257),(4027,1,64433),(4049,6,123379978989833643369629),(4051,1,11634473),(4057,1,16229),(4073,18,2664510358223690569970832766802976177600928209425832737802247763933)]

set_option maxHeartbeats 8000000 in
private theorem ok_certs_2 : certs_2.all (fun t => checkCert t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private def certs_3 : List (ℕ × ℕ × ℕ) :=
  [(4091,13,10428965306271314702943049386676465319278294720637),(4099,3,48209407609301),(4129,7,81841611349059695690716037),(4139,1,33113),(4153,3,2865139583081),(4177,1,46431533),(4201,1,4100177),(4211,3,4181612172137),(4217,1,2563937),(4219,1,168761),(4241,2,503610269),(4243,8,2941320064094844620770387478429),(4259,40,2914483992242692691161019764193069913544177628760834348882254507827326706180931935427171672076625387439993445300175138255683039593062791063400809797),(4273,1,17093),(4283,1,5276657),(4289,1,3997349),(4297,1,17189),(4337,1,242873),(4339,31,229688443816021532518853271200131733436574334006705082069510307487912836158323582179676102862494388477725300242157),(4363,1,44781833),(4409,1,2151593),(4441,1,2071371221),(4451,3,1763610917021),(4457,1,27045077),(4481,1,22458773),(4483,1,233117),(4507,1,5534597),(4513,3,367668134789),(4523,1,524669),(4547,6,1095901219968388571136797),(4561,32,34441364026198427769357900381857093032293796080826819779496601294320449418881071473660919223917771132566578719065282589),(4603,1,18413),(4643,4,365319227767393146101),(4649,42,6330276010863725933144471341092905934637926109324461352875739901535298532638584458660175620278753748288273294199382733511085262787231677106784839563492102993),(4651,3,7646322490277),(4657,2,86750597),(4673,4,13351841108229149),(4691,1,37529),(4721,11,2388701223980939711021998885868284212520733),(4723,1,5459789),(4729,1,18917),(4787,1,325517),(4793,7,3254168448374299835304959993),(4801,1,5377121),(4817,1,1483637),(4889,1,1799153),(4931,1,98621),(4937,1,631937),(4969,1,496901),(4987,1,19949),(4993,1,19973),(5003,2,100120037),(5009,1,400721),(5011,34,85303843928034409332761392528920923675410086616239433051241762315159610341962689677497823871193444689786082598999506605787179977),(5051,10,1210575019202773498659163271301218256113),(5059,1,202361),(5081,10,3211071532986832970576115016438634064281),(5099,1,54804053),(5107,1,7680929),(5113,1,6033341),(5147,2,105966437),(5153,1,27991097),(5171,1,103421),(5179,1,20717)]

set_option maxHeartbeats 8000000 in
private theorem ok_certs_3 : certs_3.all (fun t => checkCert t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private def allCerts : List (ℕ × ℕ × ℕ) := certs_0 ++ certs_1 ++ certs_2 ++ certs_3

private theorem ok_allCerts : allCerts.all (fun t => checkCert t.1 t.2.1 t.2.2) = true := by

  simp only [allCerts, List.all_append, Bool.and_eq_true]

  exact ⟨⟨⟨ok_certs_0, ok_certs_1⟩, ok_certs_2⟩, ok_certs_3⟩


private def coveredAll : Bool :=
  (List.range 5201).all fun q =>
    if isPrime5200 q && decide (q % 8 = 1 ∨ q % 8 = 3) then
      allCerts.any (fun t => t.1 == q)
    else true

set_option maxHeartbeats 4000000 in
private theorem ok_coveredAll : coveredAll = true := by
  decide +kernel

theorem solve : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2.H1 := by
  intro q hq hlo hhi
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hmod8 : (q % 8 = 5 ∨ q % 8 = 7) ∨ (q % 8 = 1 ∨ q % 8 = 3) := by omega
  rcases hmod8 with h57 | h13
  · exact solve_mod8_5_7 hq hlo h57
  · have hcov := List.all_eq_true.mp ok_coveredAll q (List.mem_range.mpr (by omega))
    have hp := isPrime5200_of_prime hq hlo hhi
    simp only [hp, Bool.true_and, decide_eq_true h13, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hcov
    obtain ⟨t, htmem, htq⟩ := hcov
    have hchk := List.all_eq_true.mp ok_allCerts t htmem
    subst htq
    exact checkCert_sound hq hlo hhi hchk

end R3H1R2H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2.H1 :=
  R3H1R2H1.solve
