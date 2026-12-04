import OMAReductions.R_oeis_a396527_R1

-- Step oeis-a396527.R1.H1: hypothesis H1 of reduction oeis-a396527.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a396527_R1_H1

open OMA.S_oeis_a396527

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private def isTinyPrimeB (n : ℕ) : Bool :=
  2 ≤ n && tinyPrimes.all (fun p => p * p > n || n % p != 0)

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma tinyPrimes_prime : ∀ p ∈ tinyPrimes, p.Prime := by decide

private lemma isTinyPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isTinyPrimeB n = true := by
  simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hn.two_le, fun p hp => ?_⟩
  by_cases hgt : p * p > n
  · exact Or.inl hgt
  · right
    intro hmod
    have hp_prime := tinyPrimes_prime p hp
    rcases hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · exact hp_prime.ne_one h1
    · have hp2 := hp_prime.two_le; nlinarith

private lemma smallPrimes_cover_aux :
    (List.range 288).all (fun q => !isTinyPrimeB q || q ∈ smallPrimes) = true := by
  decide +kernel

private lemma smallPrimes_cover : ∀ q < 288, q.Prime → q ∈ smallPrimes := by
  intro q hqlt hqp
  have h := List.all_eq_true.mp smallPrimes_cover_aux q (List.mem_range.mpr hqlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with hfalse | hmem
  · have ht := isTinyPrimeB_of_prime hqp
    rw [ht] at hfalse
    exact Bool.noConfusion hfalse
  · exact hmem

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide +kernel

private lemma isPrimeB_iff {n : ℕ} (hn : n < 288 * 288) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqsq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      nlinarith
    have hqlt : n.minFac < 288 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover n.minFac hqlt hq) with hgt | hndvd
    · omega
    · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hn_p
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hn_p.two_le, fun p hp => ?_⟩
    by_cases hgt : p * p > n
    · exact Or.inl hgt
    · right
      intro hmod
      have hp_prime := smallPrimes_prime p hp
      rcases hn_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · exact hp_prime.ne_one h1
      · have hp2 := hp_prime.two_le; nlinarith

private def isUTPB (p : ℕ) : Bool :=
  5 ≤ p && isPrimeB p && isPrimeB (p - 2)

private lemma isUTPB_iff {p : ℕ} (hp : p < 82503) : isUTPB p = true ↔ IsUpperTwinPrime p := by
  have hpB : p < 288 * 288 := by omega
  have hp2B : p - 2 < 288 * 288 := by omega
  simp only [isUTPB, IsUpperTwinPrime, Bool.and_eq_true, decide_eq_true_eq,
    isPrimeB_iff hpB, isPrimeB_iff hp2B]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h2ge : 2 ≤ p - 2 := h2.two_le
    have h5 : 5 ≤ p := by
      by_contra hlt
      have : p = 4 := by omega
      subst this
      exact absurd h1 (by decide)
    exact ⟨⟨h5, h1⟩, h2⟩

private def countPairs (rem : ℕ) (ys zs : List ℕ) : ℕ :=
  (ys.map (fun a => zs.countP (fun b => a + b == rem))).sum

private def twoPtrAux (rem : ℕ) (yv : ℕ) (goYs : List ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | zv :: zs =>
    if yv + zv < rem then goYs (zv :: zs)
    else if rem < yv + zv then twoPtrAux rem yv goYs zs
    else 1 + goYs zs

private def twoPtr (rem : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | yv :: ys, zs => twoPtrAux rem yv (twoPtr rem ys) zs

private lemma countP_eq_zero_of_all_ne {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.countP_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma countPairs_cons_right_zero (rem : ℕ) (ys : List ℕ) (zv : ℕ) (zs : List ℕ)
    (h : ∀ a ∈ ys, a + zv ≠ rem) :
    countPairs rem ys (zv :: zs) = countPairs rem ys zs := by
  unfold countPairs
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [List.countP_cons, h a ha]

private lemma twoPtrAux_eq_countPairs (rem yv : ℕ) (ys : List ℕ) (goYs : List ℕ → ℕ)
    (hy_lt : ∀ a ∈ ys, yv < a)
    (hgo : ∀ zs, zs.Pairwise (· > ·) → goYs zs = countPairs rem ys zs) :
    ∀ zs, zs.Pairwise (· > ·) → twoPtrAux rem yv goYs zs = countPairs rem (yv :: ys) zs
  | [], _ => by
    simp only [twoPtrAux, countPairs, List.countP_nil]
    have h0 : ∀ l : List ℕ, (l.map (fun _ => 0)).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact (h0 (yv :: ys)).symm
  | zv :: zs, hzs => by
    rw [List.pairwise_cons] at hzs
    obtain ⟨hz_gt, hzs'⟩ := hzs
    unfold twoPtrAux
    split_ifs with hlt hgt
    · rw [hgo (zv :: zs) (List.pairwise_cons.mpr ⟨hz_gt, hzs'⟩)]
      unfold countPairs
      simp only [List.map_cons, List.sum_cons]
      have hz0 : (zv :: zs).countP (fun b => yv + b == rem) = 0 := by
        apply countP_eq_zero_of_all_ne
        intro b hb
        simp only [beq_eq_false_iff_ne, ne_eq]
        rcases List.mem_cons.mp hb with rfl | hbt
        · omega
        · have := hz_gt b hbt; omega
      omega
    · rw [twoPtrAux_eq_countPairs rem yv ys goYs hy_lt hgo zs hzs']
      exact (countPairs_cons_right_zero rem (yv :: ys) zv zs (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hy_lt a hat; omega)).symm
    · have heq : yv + zv = rem := by omega
      rw [hgo zs hzs']
      have htail : countPairs rem ys (zv :: zs) = countPairs rem ys zs :=
        countPairs_cons_right_zero rem ys zv zs (fun a ha => by
          have := hy_lt a ha; omega)
      have h1 : countPairs rem (yv :: ys) (zv :: zs) =
          (zv :: zs).countP (fun b => yv + b == rem) + countPairs rem ys (zv :: zs) := by
        simp [countPairs]
      rw [h1, htail, List.countP_cons, heq, beq_self_eq_true, if_pos rfl]
      have hz0 : zs.countP (fun b => yv + b == rem) = 0 := by
        apply countP_eq_zero_of_all_ne
        intro b hb
        simp only [beq_eq_false_iff_ne, ne_eq]
        have := hz_gt b hb; omega
      omega

private lemma twoPtr_eq_countPairs (rem : ℕ) :
    ∀ (ys zs : List ℕ), ys.Pairwise (· < ·) → zs.Pairwise (· > ·) →
      twoPtr rem ys zs = countPairs rem ys zs
  | [], zs, _, _ => by simp [twoPtr, countPairs]
  | yv :: ys, zs, hys, hzs => by
    rw [List.pairwise_cons] at hys
    exact twoPtrAux_eq_countPairs rem yv ys (twoPtr rem ys) hys.1
      (fun zs' hzs' => twoPtr_eq_countPairs rem ys zs' hys.2 hzs') zs hzs

private def utpSlice (lo len : ℕ) : List ℕ :=
  ((List.range len).map (· + lo)).filter isUTPB

private lemma utpSlice_append (a b : ℕ) :
    utpSlice 0 a ++ utpSlice a b = utpSlice 0 (a + b) := by
  unfold utpSlice
  rw [← List.filter_append]
  congr 1
  rw [List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def]
  omega

private def utpC0 : List ℕ := [5, 7, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 181, 193, 199, 229, 241, 271, 283, 313, 349, 421, 433, 463, 523, 571, 601, 619, 643, 661, 811, 823, 829, 859, 883, 1021, 1033, 1051, 1063, 1093, 1153, 1231, 1279, 1291, 1303, 1321, 1429, 1453, 1483, 1489, 1609, 1621, 1669, 1699, 1723, 1789, 1873, 1879, 1933, 1951, 1999, 2029, 2083, 2089, 2113, 2131, 2143, 2239, 2269, 2311, 2341, 2383, 2551, 2593, 2659, 2689, 2713, 2731, 2791, 2803, 2971, 3001, 3121, 3169, 3253, 3259, 3301, 3331, 3361, 3373, 3391, 3463, 3469, 3529, 3541, 3559, 3583, 3673, 3769, 3823, 3853, 3919, 3931, 4003, 4021, 4051, 4093, 4129, 4159, 4219, 4231, 4243, 4261, 4273, 4339, 4423, 4483, 4519, 4549, 4639, 4651, 4723, 4789, 4801, 4933, 4969]
private def utpC1 : List ℕ := [5011, 5023, 5101, 5233, 5281, 5419, 5443, 5479, 5503, 5521, 5641, 5653, 5659, 5743, 5851, 5869, 5881, 6091, 6133, 6199, 6271, 6301, 6361, 6451, 6553, 6571, 6661, 6691, 6703, 6763, 6781, 6793, 6829, 6871, 6949, 6961, 7129, 7213, 7309, 7333, 7351, 7459, 7489, 7549, 7561, 7591, 7759, 7879, 7951, 8011, 8089, 8221, 8233, 8293, 8389, 8431, 8539, 8599, 8629, 8821, 8839, 8863, 8971, 9001, 9013, 9043, 9241, 9283, 9343, 9421, 9433, 9439, 9463, 9631, 9679, 9721, 9769, 9859, 9931]
private def utpC2 : List ℕ := [10009, 10039, 10069, 10093, 10141, 10273, 10303, 10333, 10429, 10459, 10501, 10531, 10711, 10861, 10891, 10939, 11059, 11071, 11119, 11161, 11173, 11353, 11491, 11551, 11701, 11719, 11779, 11833, 11941, 11971, 12043, 12073, 12109, 12163, 12241, 12253, 12379, 12541, 12613, 12823, 12919, 13003, 13009, 13219, 13339, 13399, 13681, 13693, 13711, 13723, 13759, 13831, 13879, 13903, 13933, 13999, 14011, 14083, 14251, 14323, 14389, 14449, 14551, 14563, 14593, 14629, 14869]
private def utpC3 : List ℕ := [15139, 15271, 15289, 15331, 15361, 15583, 15643, 15649, 15733, 15739, 15889, 15973, 16063, 16069, 16141, 16189, 16231, 16363, 16453, 16633, 16651, 16693, 16831, 16903, 16981, 17029, 17191, 17209, 17293, 17389, 17419, 17491, 17581, 17599, 17659, 17683, 17749, 17791, 17839, 17911, 17923, 17959, 17989, 18043, 18049, 18061, 18121, 18133, 18253, 18289, 18313, 18523, 18541, 18913, 18919, 19081, 19141, 19183, 19213, 19381, 19423, 19429, 19471, 19543, 19699, 19753, 19843, 19891, 19963, 19993]
private def utpC4 : List ℕ := [20023, 20149, 20233, 20359, 20443, 20479, 20509, 20551, 20641, 20719, 20749, 20773, 20809, 20899, 20983, 21013, 21019, 21061, 21193, 21319, 21379, 21493, 21523, 21559, 21589, 21601, 21613, 21649, 21739, 21841, 22039, 22093, 22111, 22159, 22273, 22279, 22369, 22483, 22543, 22573, 22621, 22639, 22699, 22741, 22861, 22963, 23029, 23041, 23059, 23203, 23293, 23371, 23539, 23563, 23629, 23671, 23689, 23743, 23833, 23911, 24109, 24181, 24373, 24421, 24919, 24979]
private def utpC5 : List ℕ := [25033, 25171, 25303, 25309, 25411, 25471, 25579, 25603, 25801, 25849, 25933, 25999, 26113, 26251, 26263, 26683, 26701, 26713, 26731, 26863, 26881, 26893, 26953, 27061, 27109, 27241, 27283, 27409, 27481, 27529, 27541, 27583, 27691, 27739, 27751, 27793, 27919, 27943, 28099, 28111, 28183, 28279, 28309, 28351, 28411, 28549, 28573, 28621, 28663, 28753, 29023, 29131, 29209, 29389, 29401, 29569, 29671, 29761, 29881]
private def utpC6 : List ℕ := [30013, 30091, 30139, 30271, 30391, 30469, 30493, 30559, 30841, 30853, 30871, 31081, 31123, 31153, 31183, 31249, 31321, 31393, 31513, 31543, 31723, 31729, 31771, 31849, 32029, 32059, 32119, 32143, 32191, 32299, 32323, 32371, 32413, 32443, 32533, 32563, 32611, 32719, 32803, 32833, 32911, 32941, 32971, 33073, 33151, 33181, 33289, 33331, 33349, 33589, 33601, 33619, 33751, 33769, 33811, 33829, 34033, 34129, 34159, 34213, 34261, 34303, 34369, 34471, 34501, 34513, 34591, 34651, 34759, 34843, 34849, 34963]
private def utpC7 : List ℕ := [35053, 35083, 35281, 35449, 35509, 35533, 35593, 35731, 35803, 35839, 35899, 36013, 36109, 36343, 36469, 36529, 36781, 36793, 36901, 36931, 37021, 37201, 37309, 37339, 37363, 37549, 37573, 37591, 37693, 37783, 37813, 37993, 38239, 38329, 38449, 38461, 38569, 38611, 38653, 38671, 38713, 38749, 38923, 39043, 39163, 39229, 39241, 39343, 39373, 39511, 39829, 39841]
private def utpC8 : List ℕ := [40039, 40129, 40153, 40429, 40531, 40639, 40699, 40849, 41143, 41179, 41203, 41233, 41389, 41413, 41521, 41611, 41761, 41851, 41959, 41983, 42019, 42073, 42181, 42223, 42283, 42409, 42463, 42571, 42643, 42703, 42841, 42901, 43051, 43321, 43399, 43543, 43579, 43609, 43651, 43783, 43789, 43891, 43963, 44029, 44089, 44131, 44203, 44269, 44281, 44383, 44533, 44623, 44701, 44773]
private def utpC9 : List ℕ := [45121, 45139, 45181, 45319, 45343, 45589, 45823, 46051, 46093, 46183, 46273, 46309, 46351, 46441, 46591, 46681, 46771, 46819, 46831, 47059, 47149, 47353, 47389, 47419, 47659, 47701, 47713, 47743, 47779, 47809, 48121, 48313, 48409, 48481, 48541, 48649, 48679, 48733, 48781, 48823, 48859, 48871, 48991, 49033, 49123, 49171, 49201, 49279, 49333, 49369, 49393, 49411, 49531, 49549, 49669, 49741, 49789, 49921, 49939, 49993]
private def utpC10 : List ℕ := [50023, 50053, 50131, 50263, 50461, 50551, 50593, 50893, 50971, 51061, 51133, 51199, 51241, 51343, 51349, 51421, 51439, 51481, 51721, 51769, 51829, 51871, 51973, 52069, 52183, 52291, 52363, 52543, 52711, 52861, 52903, 53089, 53149, 53173, 53233, 53269, 53281, 53551, 53593, 53611, 53719, 53899, 54013, 54403, 54421, 54499, 54541, 54583, 54631, 54919]
private def utpC11 : List ℕ := [55051, 55219, 55333, 55339, 55441, 55621, 55633, 55663, 55819, 55903, 55933, 56041, 56101, 56209, 56239, 56269, 56479, 56503, 56533, 56599, 56713, 56809, 56893, 56911, 56923, 57193, 57223, 57271, 57331, 57349, 57529, 57559, 57793, 57901, 58111, 58153, 58171, 58231, 58369, 58393, 58441, 58453, 58603, 58789, 58909, 59011, 59023, 59053, 59209, 59221, 59359, 59419, 59443, 59473, 59629, 59671]
private def utpC12 : List ℕ := [60091, 60103, 60169, 60259, 60649, 60661, 60763, 60889, 60901, 60919, 61153, 61333, 61381, 61471, 61561, 61981, 62131, 62143, 62191, 62299, 62929, 62971, 62983, 62989, 63031, 63199, 63313, 63391, 63421, 63589, 63601, 63649, 63691, 63841, 64153, 64189, 64303, 64453, 64579, 64663, 64783, 64879, 64921]
private def utpC13 : List ℕ := [65029, 65101, 65173, 65269, 65449, 65521, 65539, 65581, 65701, 65719, 65731, 65839, 65929, 65983, 66109, 66361, 66571, 66751, 66853, 66949, 67141, 67189, 67213, 67219, 67273, 67411, 67429, 67579, 67759, 67933, 68113, 68209, 68281, 68449, 68491, 68713, 68821, 68881, 68899, 69031, 69151, 69193, 69259, 69403, 69493, 69499, 69739, 69763, 69829, 69859, 69931]
private def utpC14 : List ℕ := [70003, 70123, 70141, 70183, 70201, 70381, 70459, 70489, 70573, 70621, 70843, 70879, 70921, 70951, 70981, 70999, 71263, 71329, 71341, 71389, 71413, 71473, 71551, 71713, 71809, 71881, 72091, 72103, 72169, 72223, 72229, 72253, 72271, 72469, 72649, 72673, 72871, 73039, 73063, 73363, 73609, 73681, 73849, 74101, 74161, 74203, 74383, 74413, 74509, 74611, 74719, 74731, 74761]
private def utpC15 : List ℕ := [75013, 75169, 75211, 75391, 75403, 75541, 75619, 75709, 75991, 76003, 76081, 76159, 76261, 76369, 76423, 76543, 76651, 76831, 76873, 76963, 77239, 77263, 77269, 77419, 77479, 77491, 77551, 77689, 77713, 78139, 78193, 78439, 78511, 78541, 78571, 78781, 78889, 78979, 79153, 79231, 79399, 79561, 79633, 79693, 79699, 79813, 79843, 79903, 79999]
private def utpC16 : List ℕ := [80149, 80209, 80233, 80449, 80473, 80491, 80629, 80671, 80683, 80749, 80779, 80833, 80911, 81019, 81043, 81049, 81199, 81283, 81373, 81553, 81649, 81703, 81901, 81931, 81973, 82009, 82039, 82141, 82219, 82351, 82471]

private lemma utpC0_eq : utpC0 = utpSlice 0 5000 := by decide +kernel
private lemma utpC1_eq : utpC1 = utpSlice 5000 5000 := by decide +kernel
private lemma utpC2_eq : utpC2 = utpSlice 10000 5000 := by decide +kernel
private lemma utpC3_eq : utpC3 = utpSlice 15000 5000 := by decide +kernel
private lemma utpC4_eq : utpC4 = utpSlice 20000 5000 := by decide +kernel
private lemma utpC5_eq : utpC5 = utpSlice 25000 5000 := by decide +kernel
private lemma utpC6_eq : utpC6 = utpSlice 30000 5000 := by decide +kernel
private lemma utpC7_eq : utpC7 = utpSlice 35000 5000 := by decide +kernel
private lemma utpC8_eq : utpC8 = utpSlice 40000 5000 := by decide +kernel
private lemma utpC9_eq : utpC9 = utpSlice 45000 5000 := by decide +kernel
private lemma utpC10_eq : utpC10 = utpSlice 50000 5000 := by decide +kernel
private lemma utpC11_eq : utpC11 = utpSlice 55000 5000 := by decide +kernel
private lemma utpC12_eq : utpC12 = utpSlice 60000 5000 := by decide +kernel
private lemma utpC13_eq : utpC13 = utpSlice 65000 5000 := by decide +kernel
private lemma utpC14_eq : utpC14 = utpSlice 70000 5000 := by decide +kernel
private lemma utpC15_eq : utpC15 = utpSlice 75000 5000 := by decide +kernel
private lemma utpC16_eq : utpC16 = utpSlice 80000 2503 := by decide +kernel

private def utpAll : List ℕ := utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10 ++ utpC11 ++ utpC12 ++ utpC13 ++ utpC14 ++ utpC15 ++ utpC16

private lemma utpAll_eq : utpAll = (List.range 82503).filter isUTPB := by
  have h0 : utpC0 = utpSlice 0 5000 := utpC0_eq
  have h1 : (utpC0) ++ utpC1 = utpSlice 0 10000 := by
    rw [h0, utpC1_eq, utpSlice_append]
  have h2 : (utpC0 ++ utpC1) ++ utpC2 = utpSlice 0 15000 := by
    rw [h1, utpC2_eq, utpSlice_append]
  have h3 : (utpC0 ++ utpC1 ++ utpC2) ++ utpC3 = utpSlice 0 20000 := by
    rw [h2, utpC3_eq, utpSlice_append]
  have h4 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3) ++ utpC4 = utpSlice 0 25000 := by
    rw [h3, utpC4_eq, utpSlice_append]
  have h5 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4) ++ utpC5 = utpSlice 0 30000 := by
    rw [h4, utpC5_eq, utpSlice_append]
  have h6 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5) ++ utpC6 = utpSlice 0 35000 := by
    rw [h5, utpC6_eq, utpSlice_append]
  have h7 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6) ++ utpC7 = utpSlice 0 40000 := by
    rw [h6, utpC7_eq, utpSlice_append]
  have h8 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7) ++ utpC8 = utpSlice 0 45000 := by
    rw [h7, utpC8_eq, utpSlice_append]
  have h9 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8) ++ utpC9 = utpSlice 0 50000 := by
    rw [h8, utpC9_eq, utpSlice_append]
  have h10 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9) ++ utpC10 = utpSlice 0 55000 := by
    rw [h9, utpC10_eq, utpSlice_append]
  have h11 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10) ++ utpC11 = utpSlice 0 60000 := by
    rw [h10, utpC11_eq, utpSlice_append]
  have h12 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10 ++ utpC11) ++ utpC12 = utpSlice 0 65000 := by
    rw [h11, utpC12_eq, utpSlice_append]
  have h13 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10 ++ utpC11 ++ utpC12) ++ utpC13 = utpSlice 0 70000 := by
    rw [h12, utpC13_eq, utpSlice_append]
  have h14 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10 ++ utpC11 ++ utpC12 ++ utpC13) ++ utpC14 = utpSlice 0 75000 := by
    rw [h13, utpC14_eq, utpSlice_append]
  have h15 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10 ++ utpC11 ++ utpC12 ++ utpC13 ++ utpC14) ++ utpC15 = utpSlice 0 80000 := by
    rw [h14, utpC15_eq, utpSlice_append]
  have h16 : (utpC0 ++ utpC1 ++ utpC2 ++ utpC3 ++ utpC4 ++ utpC5 ++ utpC6 ++ utpC7 ++ utpC8 ++ utpC9 ++ utpC10 ++ utpC11 ++ utpC12 ++ utpC13 ++ utpC14 ++ utpC15) ++ utpC16 = utpSlice 0 82503 := by
    rw [h15, utpC16_eq, utpSlice_append]
  have hfinal : utpAll = utpSlice 0 82503 := h16
  rw [hfinal]
  unfold utpSlice
  simp

private lemma takeWhile_le_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·)) (m : ℕ) :
    (l.takeWhile (· ≤ m)).Pairwise (· < ·) :=
  hl.sublist (List.takeWhile_prefix _).sublist

private lemma countP_takeWhile_eq (l : List ℕ) (hl : l.Pairwise (· < ·)) (m a rem : ℕ)
    (hrem : rem ≤ m) :
    (l.takeWhile (· ≤ m)).countP (fun b => a + b == rem) =
      l.countP (fun b => a + b == rem) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.countP_cons, List.countP_cons,
        ih hl.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.countP_nil]
      symm
      apply countP_eq_zero_of_all_ne
      intro b hb
      simp only [beq_eq_false_iff_ne, ne_eq]
      rcases List.mem_cons.mp hb with rfl | hbt
      · omega
      · have := hl.1 b hbt; omega

private lemma countPairs_takeWhile_eq (ys zs : List ℕ)
    (hys : ys.Pairwise (· < ·)) (hzs : zs.Pairwise (· < ·))
    (m rem : ℕ) (hrem : rem ≤ m) :
    countPairs rem (ys.takeWhile (· ≤ m)) ((zs.takeWhile (· ≤ m)).reverse) =
      countPairs rem ys zs := by
  have hrev : ∀ a, ((zs.takeWhile (· ≤ m)).reverse).countP (fun b => a + b == rem) =
      zs.countP (fun b => a + b == rem) := by
    intro a
    rw [List.countP_reverse]
    exact countP_takeWhile_eq zs hzs m a rem hrem
  unfold countPairs
  have h1 : ((ys.takeWhile (· ≤ m)).map
      (fun a => ((zs.takeWhile (· ≤ m)).reverse).countP (fun b => a + b == rem))).sum =
      ((ys.takeWhile (· ≤ m)).map (fun a => zs.countP (fun b => a + b == rem))).sum := by
    congr 1; apply List.map_congr_left; intro a _; exact hrev a
  rw [h1]
  clear h1 hrev
  induction ys with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hys
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih hys.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.map_nil, List.sum_nil]
      symm
      have hall0 : ∀ a ∈ h :: t, zs.countP (fun b => a + b == rem) = 0 := by
        intro a ha
        apply countP_eq_zero_of_all_ne
        intro b _
        simp only [beq_eq_false_iff_ne, ne_eq]
        rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hys.1 a hat; omega
      have hlist : ∀ l : List ℕ, (∀ a ∈ l, zs.countP (fun b => a + b == rem) = 0) →
          (l.map (fun a => zs.countP (fun b => a + b == rem))).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihx => simp [hl x List.mem_cons_self, ihx (fun u hu => hl u (List.mem_cons_of_mem x hu))]
      exact hlist (h :: t) hall0

private lemma list_countP_eq_finset_sum (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    l.countP (fun x => decide (p x)) = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : p a <;> simp [h] <;> omega

private lemma list_map_filter_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p a <;> simp [ih]

private lemma sum_range_map (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private def countWaysB (m : ℕ) : ℕ :=
  let u := utpAll.takeWhile (· ≤ m)
  let total := twoPtr m u u.reverse
  let diag := if m % 2 == 0 && isUTPB (m / 2) then 1 else 0
  (total - diag) / 2

private lemma card_filter_lt_eq (S : Finset (ℕ × ℕ)) (hswap : ∀ pq ∈ S, pq.swap ∈ S) :
    2 * (S.filter (fun pq => pq.1 < pq.2)).card + (S.filter (fun pq => pq.1 = pq.2)).card = S.card := by
  set Slt := S.filter (fun pq => pq.1 < pq.2)
  set Sgt := S.filter (fun pq => pq.2 < pq.1)
  set Seq := S.filter (fun pq => pq.1 = pq.2)
  have hunion : Slt ∪ Sgt ∪ Seq = S := by
    ext pq
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy pq.1 pq.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hcard_rel : Slt.card + Sgt.card + Seq.card = S.card := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]
  have hsymm : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun pq _ => pq.swap) ?_ ?_ ?_
    · intro pq hpq
      simp only [Slt, Sgt, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at hpq ⊢
      exact ⟨hswap pq hpq.1, hpq.2⟩
    · intro p1 _ p2 _ h; exact Prod.swap_injective h
    · intro pq hpq
      refine ⟨pq.swap, ?_, Prod.swap_swap pq⟩
      simp only [Slt, Sgt, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at hpq ⊢
      exact ⟨hswap pq hpq.1, hpq.2⟩
  omega

private def utpPairs (M m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range M).filter
    (fun pq => isUTPB pq.1 = true ∧ isUTPB pq.2 = true ∧ pq.1 + pq.2 = m)

private lemma twoPtr_utp_eq_card (m : ℕ) :
    twoPtr m (utpAll.takeWhile (· ≤ m)) ((utpAll.takeWhile (· ≤ m)).reverse) = (utpPairs 82503 m).card := by
  have hutp : utpAll.Pairwise (· < ·) :=
    utpAll_eq ▸ (List.pairwise_lt_range).filter isUTPB
  rw [twoPtr_eq_countPairs _ _ _ (takeWhile_le_pairwise hutp m)
    (List.pairwise_reverse.mpr (takeWhile_le_pairwise hutp m))]
  rw [countPairs_takeWhile_eq utpAll utpAll hutp hutp m m le_rfl]
  unfold utpPairs
  rw [Finset.card_filter, Finset.sum_product]
  unfold countPairs
  rw [utpAll_eq, list_map_filter_sum, sum_range_map]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : isUTPB p = true
  · rw [if_pos hp]
    have hc : ((List.range 82503).filter isUTPB).countP (fun b => p + b == m) =
        (((List.range 82503).filter isUTPB).map (fun b => if p + b = m then 1 else 0)).sum := by
      have h1 := list_countP_eq_finset_sum ((List.range 82503).filter isUTPB) (fun b => p + b = m)
      convert h1 using 2
      funext b
      rfl
    rw [hc, list_map_filter_sum, sum_range_map]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : isUTPB q = true
    · rw [if_pos hq]
      have hiff : (p + q = m) ↔ (isUTPB p = true ∧ isUTPB q = true ∧ p + q = m) := by
        simp [hp, hq]
      exact if_congr hiff rfl rfl
    · rw [if_neg hq, if_neg (by simp [hq])]
  · rw [if_neg hp]
    symm
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg (by simp [hp])]

private lemma diag_utp_eq_card (M m : ℕ) (hm : m < M) :
    (if m % 2 == 0 && isUTPB (m / 2) then 1 else 0) =
      ((utpPairs M m).filter (fun pq => pq.1 = pq.2)).card := by
  by_cases h : m % 2 = 0 ∧ isUTPB (m / 2) = true
  · have hb : (m % 2 == 0 && isUTPB (m / 2)) = true := by simp [h.1, h.2]
    rw [if_pos hb]
    have hset : (utpPairs M m).filter (fun pq => pq.1 = pq.2) = {(m / 2, m / 2)} := by
      ext ⟨p, q⟩
      simp only [utpPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, _, heq⟩, rfl⟩; omega
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨by omega, by omega⟩, h.2, h.2, by omega⟩, rfl⟩
    rw [hset, Finset.card_singleton]
  · have hb : (m % 2 == 0 && isUTPB (m / 2)) = false := by
      cases hc : (m % 2 == 0 && isUTPB (m / 2))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact h hc
    rw [if_neg (by simp [hb])]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨p, q⟩ hmem
    simp only [utpPairs, Finset.mem_filter] at hmem
    obtain ⟨⟨_, hp, _, heq⟩, rfl⟩ := hmem
    apply h
    have hpq : p = m / 2 := by omega
    subst hpq
    exact ⟨by omega, hp⟩

private lemma ways_eq_utpPairs_lt (M m : ℕ) (hM : M ≤ 82503) (hm : m < M) :
    ways m = ((utpPairs M m).filter (fun pq => pq.1 < pq.2)).card := by
  unfold ways
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext ⟨p, q⟩
  simp only [Set.mem_setOf_eq, Finset.mem_coe, utpPairs, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hp, hq, heq⟩
    have hpM : p < M := by omega
    have hqM : q < M := by omega
    exact ⟨⟨⟨hpM, hqM⟩, (isUTPB_iff (by omega)).mpr hp, (isUTPB_iff (by omega)).mpr hq, heq⟩, hlt⟩
  · rintro ⟨⟨⟨hpM, hqM⟩, hp, hq, heq⟩, hlt⟩
    exact ⟨hlt, (isUTPB_iff (by omega)).mp hp, (isUTPB_iff (by omega)).mp hq, heq⟩

private lemma utpPairs_swap (M m : ℕ) : ∀ pq ∈ utpPairs M m, pq.swap ∈ utpPairs M m := by
  intro pq hpq
  simp only [utpPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.fst_swap, Prod.snd_swap] at hpq ⊢
  exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, by omega⟩

private lemma ways_eq_countWaysB_aux (M m : ℕ) (hM : M ≤ 82503) (hm : m < M)
    (htw : twoPtr m (utpAll.takeWhile (· ≤ m)) ((utpAll.takeWhile (· ≤ m)).reverse) = (utpPairs M m).card) :
    ways m = countWaysB m := by
  rw [ways_eq_utpPairs_lt M m hM hm]
  have hcard_rel := card_filter_lt_eq (utpPairs M m) (utpPairs_swap M m)
  dsimp only [countWaysB]
  rw [htw, diag_utp_eq_card M m hm]
  omega

private lemma ways_eq_countWaysB (m : ℕ) (hm : m < 82503) : ways m = countWaysB m :=
  ways_eq_countWaysB_aux 82503 m le_rfl hm (twoPtr_utp_eq_card m)
private def witnessM : List ℕ := [0, 12, 50, 116, 242, 290, 212, 704, 662, 1292, 1334, 2072, 1892, 2342, 3722, 3614, 2312, 3542, 4790, 4412, 6122, 4202, 3572, 5702, 5252, 6722, 5852, 6512, 8402, 10892, 8192, 6932, 10952, 10292, 11972, 10922, 14282, 11552, 16382, 17252, 17222, 18062, 16172, 18482, 13862, 20132, 17852, 16592, 23102, 22472, 28382, 24992, 29822, 28562, 21212, 32342, 34232, 27722, 34202, 22682, 27302, 33812, 33392, 35072, 43682, 38810, 30032, 44312, 47462, 34412, 37622, 46412, 40952, 43472, 50822, 56492, 36962, 52292, 54602, 39272, 46202, 51482, 63002, 68252, 51872, 43892, 59672, 77282, 79802, 71402, 66572, 61712, 70382, 72932, 67652, 55862, 64262, 71192, 82502, 74342, 78962]

private def checkOne (n : ℕ) : Bool :=
  let m := witnessM.getD n 0
  m < 82503 && countWaysB m == n

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => checkOne (lo + i))

private lemma checkChunk0 : checkRange 1 20 = true := by decide +kernel
private lemma checkChunk1 : checkRange 21 20 = true := by decide +kernel
private lemma checkChunk2 : checkRange 41 20 = true := by decide +kernel
private lemma checkChunk3 : checkRange 61 20 = true := by decide +kernel
private lemma checkChunk4 : checkRange 81 20 = true := by decide +kernel

private lemma checkOne_true (n : ℕ) (hn1 : 1 ≤ n) (hn100 : n ≤ 100) : checkOne n = true := by
  if h0 : n ≤ 20 then
    have := List.all_eq_true.mp checkChunk0 (n - 1) (List.mem_range.mpr (by omega))
    rwa [show 1 + (n - 1) = n by omega] at this
  else if h1 : n ≤ 40 then
    have := List.all_eq_true.mp checkChunk1 (n - 21) (List.mem_range.mpr (by omega))
    rwa [show 21 + (n - 21) = n by omega] at this
  else if h2 : n ≤ 60 then
    have := List.all_eq_true.mp checkChunk2 (n - 41) (List.mem_range.mpr (by omega))
    rwa [show 41 + (n - 41) = n by omega] at this
  else if h3 : n ≤ 80 then
    have := List.all_eq_true.mp checkChunk3 (n - 61) (List.mem_range.mpr (by omega))
    rwa [show 61 + (n - 61) = n by omega] at this
  else
    have := List.all_eq_true.mp checkChunk4 (n - 81) (List.mem_range.mpr (by omega))
    rwa [show 81 + (n - 81) = n by omega] at this

theorem h1 : OMA.R_oeis_a396527_R1.H1 := by
  intro n hn100 hn1
  have hck := checkOne_true n hn1 hn100
  unfold checkOne at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨hmlt, hcnt⟩ := hck
  refine ⟨witnessM.getD n 0, ?_⟩
  rw [ways_eq_countWaysB _ hmlt]
  exact hcnt

end OMA.P_oeis_a396527_R1_H1

theorem OMA.solution : OMA.R_oeis_a396527_R1.H1 :=
  OMA.P_oeis_a396527_R1_H1.h1
