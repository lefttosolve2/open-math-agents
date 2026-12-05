import OMAReductions.R_oeis_a401787_R1
import Mathlib

namespace OeisA401787R1H1
private def maskS1 : ℕ := 585619824295159980
private def primS1 : ℕ := 1922760350154212639070

private def isPrimeS1 (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskS1 n else (Nat.gcd n primS1 == 1)

private lemma isPrimeS1_le : (List.range 60).all (fun n => isPrimeS1 n == decide n.Prime) = true := by
  decide +kernel

private lemma primS1_eq : primS1 = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primS1_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primS1 := by
  rw [primS1_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrimeS1_iff (n : ℕ) (hn : n ≤ 3720) : isPrimeS1 n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrimeS1_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrimeS1, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primS1 := primS1_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primS1 := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primS1_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def maskB : ℕ := 1658085707730602290425003353058651242560394062965348273021638980060881589203509243801804141031151469751336029486775825969369891360853699492556806529242414349268308883532177934452301808049383573536511112688875204805881713970190979348481172659521358437936947822200701432461241022210276453998153568491373812751434277711989661378732
private def primB : ℕ := 33308199848051381121761983257652332667252684881347130037770023695978893467808232098034653532484207530215385043627083496564465726801140578880398267933882930223691274539014153923972626394282848317209772560628132094413306444414706939867319195068313584886410922813638338777899173895670090186319691008894937551933396043689754624598820164310276169779509874848419066471974451792834853883796141412313246062197254266926592530683974726105769451882666437992170415110

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 1087 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma maskB_ok : (List.range 1088).all (fun n => Nat.testBit maskB n == isPrimeS1 n) = true := by
  decide +kernel

private lemma primB_ok : (List.range 1088).all (fun p => !isPrimeS1 p || decide (primB % p = 0)) = true := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 1087) : p ∣ primB := by
  have h := List.all_eq_true.mp primB_ok p (List.mem_range.mpr (by omega))
  have hps : isPrimeS1 p = true := (isPrimeS1_iff p (by omega)).mpr hp
  simp only [hps, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

private lemma isPrime_small_prime (n : ℕ) (hn : n ≤ 1190280) (h : isPrime_small n = true) : n.Prime := by
  by_cases hle : n ≤ 1087
  · simp only [isPrime_small, hle, ↓reduceIte] at h
    have hm := List.all_eq_true.mp maskB_ok n (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hm
    rw [h] at hm
    exact (isPrimeS1_iff n (by omega)).mp hm.symm
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq] at h
    by_contra hnp
    set m := n.minFac
    have hm : m.Prime := Nat.minFac_prime (by omega)
    have hmdvd : m ∣ n := Nat.minFac_dvd n
    have hmsq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmlt : m < 1091 := by nlinarith
    have hmle : m ≤ 1087 := by
      have hne1088 : m ≠ 1088 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1089 : m ≠ 1089 := fun h => absurd (h ▸ hm) (by norm_num)
      have hne1090 : m ≠ 1090 := fun h => absurd (h ▸ hm) (by norm_num)
      omega
    have hmprim : m ∣ primB := primB_dvd_of_prime m hm hmle
    have hd1 : m ∣ 1 := by rw [← h]; exact Nat.dvd_gcd hmdvd hmprim
    exact hm.not_dvd_one hd1


private lemma primB_foldl_eq :
    primB = (List.range 1088).foldl (fun acc p => if isPrimeS1 p then acc * p else acc) 1 := by
  decide +kernel

private lemma foldl_coprime (n : ℕ) (hn : n.Prime) (hgt : 1087 < n) :
    ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x ≤ 1087) → Nat.Coprime n acc →
      Nat.Coprime n (l.foldl (fun a p => if isPrimeS1 p then a * p else a) acc)
  | [], acc, _, hcop => hcop
  | x :: xs, acc, hle, hcop => by
    simp only [List.foldl_cons]
    apply foldl_coprime n hn hgt xs _ (fun y hy => hle y (List.mem_cons_of_mem x hy))
    split_ifs with h
    · have hxle : x ≤ 1087 := hle x List.mem_cons_self
      have hxp : x.Prime := (isPrimeS1_iff x (by omega)).mp h
      have hcx : Nat.Coprime n x := (Nat.coprime_primes hn hxp).mpr (by omega)
      exact hcop.mul_right hcx
    · exact hcop

private lemma isPrime_small_of_prime (n : ℕ) (hp : n.Prime) : isPrime_small n = true := by
  by_cases hle : n ≤ 1087
  · simp only [isPrime_small, hle, ↓reduceIte]
    have hm := List.all_eq_true.mp maskB_ok n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hm
    rw [hm]
    exact (isPrimeS1_iff n (by omega)).mpr hp
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    rw [primB_foldl_eq]
    exact foldl_coprime n hp (by omega) (List.range 1088) 1
      (fun x hx => by have := List.mem_range.mp hx; omega) (Nat.coprime_one_right n)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 1190280) : isPrime_small n = true ↔ n.Prime :=
  ⟨isPrime_small_prime n hn, isPrime_small_of_prime n⟩

private lemma quad_mod30 (q : ℕ) (hgt : 5 < q) (hq : OMA.S_oeis_a401787.IsPrimeQuadruplet q) :
    q % 30 = 11 := by
  rcases hq with ⟨hp0, hp2, hp6, hp8⟩
  have h2 : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp0 with rfl | ho
    · omega
    · exact ho
  have h3 : q % 3 = 2 := by
    have h0 : q % 3 ≠ 0 := fun h => by
      have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp0).mp hd with h1 | h1 <;> omega
    have h1 : q % 3 ≠ 1 := fun h => by
      have hd : 3 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hp2).mp hd with h1 | h1 <;> omega
    omega
  have h5 : q % 5 = 1 := by
    have h0 : q % 5 ≠ 0 := fun h => by
      have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp0).mp hd with h1 | h1 <;> omega
    have h2' : q % 5 ≠ 2 := fun h => by
      have hd : 5 ∣ q + 8 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hp8).mp hd with h1 | h1 <;> omega
    have h3' : q % 5 ≠ 3 := fun h => by
      have hd : 5 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hp2).mp hd with h1 | h1 <;> omega
    have h4' : q % 5 ≠ 4 := fun h => by
      have hd : 5 ∣ q + 6 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hp6).mp hd with h1 | h1 <;> omega
    omega
  omega

private def isQuadB (q : ℕ) : Bool :=
  isPrime_small q && isPrime_small (q + 2) && isPrime_small (q + 6) && isPrime_small (q + 8)

private lemma isQuadB_iff (q : ℕ) (hq : q + 8 ≤ 1190280) :
    isQuadB q = true ↔ OMA.S_oeis_a401787.IsPrimeQuadruplet q := by
  simp only [isQuadB, OMA.S_oeis_a401787.IsPrimeQuadruplet, Bool.and_eq_true,
    isPrime_small_iff _ (by omega : q ≤ 1190280),
    isPrime_small_iff _ (by omega : q + 2 ≤ 1190280),
    isPrime_small_iff _ (by omega : q + 6 ≤ 1190280),
    isPrime_small_iff _ hq]
  tauto

private def qArr : Array ℕ := #[5, 11, 101, 191, 821, 1481, 1871, 2081, 3251, 3461, 5651, 9431, 13001, 15641, 15731, 16061, 18041, 18911, 19421, 21011, 22271, 25301, 31721, 34841, 43781, 51341, 55331, 62981, 67211, 69491, 72221, 77261, 79691, 81041, 82721, 88811, 97841, 99131, 101111, 109841, 116531, 119291, 122201, 135461, 144161, 157271, 165701, 166841, 171161, 187631, 194861, 195731, 201491, 201821, 217361, 225341, 240041, 243701, 247601, 247991, 257861, 260411, 266681, 268811, 276041, 284741, 285281, 294311, 295871, 299471, 300491, 301991, 326141, 334421, 340931, 346391, 347981, 354251, 358901, 361211, 375251, 388691, 389561, 392261, 394811, 397541, 397751, 402131, 402761, 412031, 419051, 420851, 427241, 442571, 444341, 452531, 463451, 465161, 467471, 470081, 477011, 490571, 495611, 500231, 510611, 518801, 536441, 536771, 539501, 549161, 559211, 563411, 570041, 572651, 585911, 594821, 597671, 607301, 622241, 626621, 632081, 632321, 633461, 633791, 654161, 657491, 661091, 663581, 664661, 666431, 680291, 681251, 691721, 705161, 715151, 734471, 736361, 739391, 768191, 773021, 795791, 803441, 814061, 822161, 823721, 829721, 833711, 837071, 845981, 854921, 855731, 857951, 875261, 876011, 881471, 889871, 907391, 930071, 938051, 946661, 954971, 958541, 959471, 976301, 978071, 983441, 1002341, 1003361, 1006301, 1006331, 1008851, 1015361, 1022381, 1022501, 1023941, 1027751, 1043591, 1063961, 1065011, 1068251, 1068701, 1091261, 1093061, 1093991, 1100831, 1117601, 1117811, 1118861, 1120541, 1121831, 1122131, 1126661, 1137881, 1146791, 1155611, 1156031, 1157831, 1163711, 1167701, 1168241, 1170131]

private def okGap (i : ℕ) : Bool :=
  let a := qArr[i]!
  let b := qArr[i + 1]!
  let ja := (a - 11) / 30
  let jb := (b - 11) / 30
  decide (11 ≤ a) && decide (a % 30 = 11) && decide (b % 30 = 11) &&
  decide (a < b) && decide (b + 8 ≤ 1190280) && isQuadB b &&
  (List.range (jb - ja - 1)).all (fun k => !isQuadB (30 * (ja + 1 + k) + 11))

private lemma g0 : (List.range 25).all (fun k => okGap (1 + k)) = true := by decide +kernel
private lemma g1 : (List.range 25).all (fun k => okGap (26 + k)) = true := by decide +kernel
private lemma g2 : (List.range 25).all (fun k => okGap (51 + k)) = true := by decide +kernel
private lemma g3 : (List.range 25).all (fun k => okGap (76 + k)) = true := by decide +kernel
private lemma g4 : (List.range 25).all (fun k => okGap (101 + k)) = true := by decide +kernel
private lemma g5 : (List.range 25).all (fun k => okGap (126 + k)) = true := by decide +kernel
private lemma g6 : (List.range 25).all (fun k => okGap (151 + k)) = true := by decide +kernel
private lemma g7 : (List.range 24).all (fun k => okGap (176 + k)) = true := by decide +kernel

private lemma okGap_all (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 199) : okGap i = true := by
  by_cases ha : i < 26
  · have := List.all_eq_true.mp g0 (i - 1) (List.mem_range.mpr (by omega))
    rwa [show 1 + (i - 1) = i by omega] at this
  · by_cases hb : i < 51
    · have := List.all_eq_true.mp g1 (i - 26) (List.mem_range.mpr (by omega))
      rwa [show 26 + (i - 26) = i by omega] at this
    · by_cases hc : i < 76
      · have := List.all_eq_true.mp g2 (i - 51) (List.mem_range.mpr (by omega))
        rwa [show 51 + (i - 51) = i by omega] at this
      · by_cases hd : i < 101
        · have := List.all_eq_true.mp g3 (i - 76) (List.mem_range.mpr (by omega))
          rwa [show 76 + (i - 76) = i by omega] at this
        · by_cases he : i < 126
          · have := List.all_eq_true.mp g4 (i - 101) (List.mem_range.mpr (by omega))
            rwa [show 101 + (i - 101) = i by omega] at this
          · by_cases hf : i < 151
            · have := List.all_eq_true.mp g5 (i - 126) (List.mem_range.mpr (by omega))
              rwa [show 126 + (i - 126) = i by omega] at this
            · by_cases hg : i < 176
              · have := List.all_eq_true.mp g6 (i - 151) (List.mem_range.mpr (by omega))
                rwa [show 151 + (i - 151) = i by omega] at this
              · have := List.all_eq_true.mp g7 (i - 176) (List.mem_range.mpr (by omega))
                rwa [show 176 + (i - 176) = i by omega] at this

private lemma q0_eq : qArr[0]! = 5 := by decide +kernel
private lemma q1_eq : qArr[1]! = 11 := by decide +kernel

private lemma qArr_quad (i : ℕ) (hi : i ≤ 200) : OMA.S_oeis_a401787.IsPrimeQuadruplet qArr[i]! := by
  match i with
  | 0 => rw [q0_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  | 1 => rw [q1_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  | m + 2 =>
    have h := okGap_all (m + 1) (by omega) (by omega)
    simp only [okGap, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (isQuadB_iff _ h.1.1.2).mp h.1.2

open Classical in
private lemma qArr_count (i : ℕ) (hi : i ≤ 200) :
    Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet qArr[i]! = i := by
  induction i with
  | zero =>
    rw [q0_eq]
    have hno : ∀ x < 5, ¬ OMA.S_oeis_a401787.IsPrimeQuadruplet x := by
      intro x hx
      interval_cases x <;> norm_num [OMA.S_oeis_a401787.IsPrimeQuadruplet]
    have step0 : ∀ d, d ≤ 5 → Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet d = 0 := by
      intro d hd; induction d with
      | zero => simp
      | succ k ihk => rw [Nat.count_succ, ihk (by omega), if_neg (hno k (by omega))]
    exact step0 5 le_rfl
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rw [q1_eq]
      have h5 : Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet 5 = 0 := by
        simpa [q0_eq] using ih (by omega)
      have h6 : Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet 6 = 1 := by
        rw [Nat.count_succ, h5, if_pos (by simpa [q0_eq] using qArr_quad 0 (by omega))]
      have hno : ∀ x, 6 ≤ x → x < 11 → ¬ OMA.S_oeis_a401787.IsPrimeQuadruplet x := by
        intro x h1 h2
        interval_cases x <;> norm_num [OMA.S_oeis_a401787.IsPrimeQuadruplet]
      have step : ∀ d, d ≤ 5 → Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet (6 + d) = 1 := by
        intro d hd; induction d with
        | zero => simpa using h6
        | succ k ihk =>
          rw [show 6 + (k + 1) = (6 + k) + 1 by omega, Nat.count_succ, ihk (by omega),
              if_neg (hno (6 + k) (by omega) (by omega))]
      exact step 5 le_rfl
    · have h := okGap_all m (by omega) (by omega)
      simp only [okGap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨⟨⟨⟨ha11, hamod⟩, hbmod⟩, hlt⟩, hble⟩, _⟩, hgap⟩
      have hm_cnt := ih (by omega)
      have hqm := qArr_quad m (by omega)
      generalize ha_eq : qArr[m]! = a at ha11 hamod hlt hgap hm_cnt hqm ⊢
      generalize hb_eq : qArr[m + 1]! = b at hbmod hlt hble hgap ⊢
      have hstep : Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet (a + 1) = m + 1 := by
        rw [Nat.count_succ, hm_cnt, if_pos hqm]
      suffices hsuff : ∀ d, d ≤ b - (a + 1) →
          Nat.count OMA.S_oeis_a401787.IsPrimeQuadruplet (a + 1 + d) = m + 1 by
        have := hsuff (b - (a + 1)) le_rfl
        rwa [show a + 1 + (b - (a + 1)) = b by omega] at this
      intro d hd
      induction d with
      | zero => simpa using hstep
      | succ k ihk =>
        rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Nat.count_succ, ihk (by omega)]
        have hnq : ¬ OMA.S_oeis_a401787.IsPrimeQuadruplet (a + 1 + k) := by
          intro hq
          have hmod := quad_mod30 (a + 1 + k) (by omega) hq
          set x := a + 1 + k
          set ja := (a - 11) / 30
          set jb := (b - 11) / 30
          set jx := (x - 11) / 30
          have hx_eq : 30 * jx + 11 = x := by omega
          have hja_eq : 30 * ja + 11 = a := by omega
          have hjb_eq : 30 * jb + 11 = b := by omega
          have hidx_lt : jx - ja - 1 < jb - ja - 1 := by omega
          have hfalse := hgap (jx - ja - 1) hidx_lt
          have hidx_eq : 30 * (ja + 1 + (jx - ja - 1)) + 11 = x := by omega
          rw [hidx_eq] at hfalse
          have htrue : isQuadB x = true := (isQuadB_iff x (by omega)).mpr hq
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        simp [hnq]

open Classical in
private lemma qArr_eq_nth (i : ℕ) (hi : i ≤ 200) :
    qArr[i]! = Nat.nth OMA.S_oeis_a401787.IsPrimeQuadruplet i := by
  have h1 := qArr_count i hi
  have h2 := Nat.nth_count (p := OMA.S_oeis_a401787.IsPrimeQuadruplet) (qArr_quad i hi)
  rw [h1] at h2
  exact h2.symm

private lemma okIntervals : (List.range 201).all (fun n =>
    if n < 5 then true
    else
      let p := qArr[n - 1]!
      let q := qArr[n]!
      decide (p + 8 < q) && decide (q < 2 * (p + 8))) = true := by decide +kernel

end OeisA401787R1H1

open OeisA401787R1H1 in
theorem OMA.solution : OMA.R_oeis_a401787_R1.H1 := by
  intro n h1 h2
  have hi := List.all_eq_true.mp okIntervals n (List.mem_range.mpr (by omega))
  have hc : ¬ (n < 5) := by omega
  simp only [hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with ⟨hlt1, hlt2⟩
  have hp_eq : OMA.S_oeis_a401787.A007530 n = qArr[n - 1]! :=
    (qArr_eq_nth (n - 1) (by omega)).symm
  unfold OMA.S_oeis_a401787.a
  rw [hp_eq]
  have hfin : {q : ℕ | qArr[n - 1]! + 8 < q ∧ q < 2 * (qArr[n - 1]! + 8) ∧
      OMA.S_oeis_a401787.IsPrimeQuadruplet q}.Finite := by
    apply (Finset.range (2 * (qArr[n - 1]! + 8))).finite_toSet.subset
    intro q hq
    exact Finset.mem_range.mpr hq.2.1
  have hpos : 0 < {q : ℕ | qArr[n - 1]! + 8 < q ∧ q < 2 * (qArr[n - 1]! + 8) ∧
      OMA.S_oeis_a401787.IsPrimeQuadruplet q}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨qArr[n]!, hlt1, hlt2, qArr_quad n (by omega)⟩
  omega
