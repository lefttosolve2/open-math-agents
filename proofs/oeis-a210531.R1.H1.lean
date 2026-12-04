import OMAReductions.R_oeis_a210531_R1
import Mathlib

namespace OeisA210531R1H1

private def IsPract (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

private lemma isPract_one : IsPract 1 := by
  refine ⟨by omega, fun k hk => ?_⟩
  simp only [Nat.divisors_one, Finset.sum_singleton] at hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma exists_digits_le (S p : ℕ) (hp : 2 ≤ p) (hstep : p ≤ S + 1) :
    ∀ e k : ℕ, k ≤ S * ∑ j ∈ Finset.range (e + 1), p ^ j →
      ∃ f : ℕ → ℕ, (∀ j ≤ e, f j ≤ S) ∧ ∑ j ∈ Finset.range (e + 1), f j * p ^ j = k
  | 0, k, hk => by
      simp at hk ⊢
      exact ⟨fun _ => k, hk, rfl⟩
  | e + 1, k, hk => by
      have hgeom : ∑ j ∈ Finset.range (e + 2), p ^ j = 1 + p * ∑ j ∈ Finset.range (e + 1), p ^ j := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [hgeom, mul_add, mul_one] at hk
      set M := S * ∑ j ∈ Finset.range (e + 1), p ^ j
      have hMul : S * (p * ∑ j ∈ Finset.range (e + 1), p ^ j) = p * M := by ring
      rw [hMul] at hk
      have hqr : ∃ q r : ℕ, q ≤ M ∧ r ≤ S ∧ r + p * q = k := by
        by_cases hle : k ≤ p * M
        · refine ⟨k / p, k % p, ?_, ?_, ?_⟩
          · exact Nat.div_le_of_le_mul hle
          · have := Nat.mod_lt k (show 0 < p by omega); omega
          · have := Nat.div_add_mod k p; omega
        · refine ⟨M, k - p * M, le_rfl, by omega, by omega⟩
      rcases hqr with ⟨q, r, hqM, hrS, hkr⟩
      obtain ⟨g, hgS, hgsum⟩ := exists_digits_le S p hp hstep e q hqM
      refine ⟨fun j => match j with | 0 => r | j' + 1 => g j', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hrS
        | succ j' => exact hgS j' (by omega)
      · rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        have htail : ∑ x ∈ Finset.range (e + 1), g x * p ^ (x + 1) = p * q := by
          rw [← hgsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']; ring
        rw [htail, hkr]

private lemma mul_pow_inj {a p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p)
    {u1 u2 j1 j2 : ℕ} (hu1 : u1 ∣ a) (hu2 : u2 ∣ a) (heq : u1 * p ^ j1 = u2 * p ^ j2) :
    u1 = u2 ∧ j1 = j2 := by
  have hc1 : ¬ p ∣ u1 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu1) dvd_rfl))
  have hc2 : ¬ p ∣ u2 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu2) dvd_rfl))
  have hj : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | he | hgt
    · exfalso
      have h1 : p ^ j1 * u1 = p ^ j1 * (u2 * p ^ (j2 - j1)) := by
        have : p ^ j2 = p ^ j1 * p ^ (j2 - j1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [this] at heq; linarith
      have h2 : u1 = u2 * p ^ (j2 - j1) := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j1) h1
      have h3 : p ∣ p ^ (j2 - j1) := dvd_pow_self p (by omega)
      exact hc1 (h2 ▸ dvd_mul_of_dvd_right h3 u2)
    · exact he
    · exfalso
      have h1 : p ^ j2 * (u1 * p ^ (j1 - j2)) = p ^ j2 * u2 := by
        have : p ^ j1 = p ^ j2 * p ^ (j1 - j2) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [this] at heq; linarith
      have h2 : u1 * p ^ (j1 - j2) = u2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j2) h1
      have h3 : p ∣ p ^ (j1 - j2) := dvd_pow_self p (by omega)
      exact hc2 (h2 ▸ dvd_mul_of_dvd_right h3 u1)
  subst hj
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j1) heq, rfl⟩

private lemma divisors_mul_prime_pow_eq {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    (a * p ^ e).divisors = (a.divisors ×ˢ Finset.range (e + 1)).image (fun x => x.1 * p ^ x.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    set u := Nat.gcd d a
    have hud : u ∣ d := Nat.gcd_dvd_left d a
    have hua : u ∣ a := Nat.gcd_dvd_right d a
    set v := d / u
    have huv : u * v = d := Nat.mul_div_cancel' hud
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_right d ha
    have hv_cop : Nat.Coprime v (a / u) := by
      have h := Nat.coprime_div_gcd_div_gcd hu_pos
      exact h
    have hv_dvd : v ∣ (a / u) * p ^ e := by
      have h1 : u * v ∣ u * ((a / u) * p ^ e) := by
        rw [huv, ← mul_assoc, Nat.mul_div_cancel' hua]; exact hd
      exact (mul_dvd_mul_iff_left (by omega)).mp h1
    have hv_pe : v ∣ p ^ e := hv_cop.dvd_of_dvd_mul_left hv_dvd
    obtain ⟨j, hje, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hv_pe
    exact ⟨u, j, ⟨⟨hua, by omega⟩, by omega⟩, hv_eq ▸ huv⟩
  · rintro ⟨u, j, ⟨⟨hua, _⟩, hje⟩, rfl⟩
    refine ⟨mul_dvd_mul hua (pow_dvd_pow p (by omega)), ?_⟩
    exact mul_ne_zero (by omega) (pow_ne_zero e hp.ne_zero)

private lemma sum_divisors_mul_prime_pow {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    ∑ d ∈ (a * p ^ e).divisors, d = (∑ u ∈ a.divisors, u) * ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [divisors_mul_prime_pow_eq ha hp hcop, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
    obtain ⟨h1, h2⟩ := mul_pow_inj hp hcop hx.1.1 hy.1.1 hxy
    exact Prod.ext h1 h2

private lemma isPract_mul_prime_pow {a p e : ℕ} (ha : IsPract a) (hp : p.Prime) (hcop : Nat.Coprime a p)
    (hstep : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPract (a * p ^ e) := by
  classical
  refine ⟨Nat.mul_pos ha.1 (pow_pos hp.pos e), fun k hk => ?_⟩
  rw [sum_divisors_mul_prime_pow ha.1 hp hcop] at hk
  obtain ⟨f, hfS, hfsum⟩ := exists_digits_le (∑ d ∈ a.divisors, d) p hp.two_le hstep e k hk
  have hchoose : ∀ j : ℕ, ∃ s : Finset ℕ, s ⊆ a.divisors ∧ (j ≤ e → ∑ u ∈ s, u = f j) := by
    intro j
    by_cases hj : j ≤ e
    · obtain ⟨s, hs1, hs2⟩ := ha.2 (f j) (hfS j hj)
      exact ⟨s, hs1, fun _ => hs2⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hj⟩
  choose s hs_sub hs_sum using hchoose
  set T := ((Finset.range (e + 1)).sigma (fun j => s j)).image (fun x => x.2 * p ^ x.1)
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    simp only [T, Finset.mem_image, Finset.mem_sigma, Finset.mem_range] at hd
    rcases hd with ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
    rw [divisors_mul_prime_pow_eq ha.1 hp hcop]
    exact Finset.mem_image.mpr ⟨(u, j), Finset.mem_product.mpr ⟨hs_sub j hu, Finset.mem_range.mpr hj⟩, rfl⟩
  · rw [Finset.sum_image]
    · rw [Finset.sum_sigma, ← hfsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only
      rw [← Finset.sum_mul, hs_sum j (by have := Finset.mem_range.mp hj; omega)]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hx1 : x.2 ∣ a := (Nat.mem_divisors.mp (hs_sub x.1 hx.2)).1
      have hy1 : y.2 ∣ a := (Nat.mem_divisors.mp (hs_sub y.1 hy.2)).1
      obtain ⟨hu, hj⟩ := mul_pow_inj hp hcop hx1 hy1 hxy
      exact Sigma.ext hj (heq_of_eq hu)

private def stripPow : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, m, _ => (0, m, 1)
  | fuel + 1, m, p =>
      if p ≤ 1 then (0, m, 1)
      else if m % p == 0 then
        let res := stripPow fuel (m / p) p
        (res.1 + 1, res.2.1, 1 + p * res.2.2)
      else (0, m, 1)

private lemma stripPow_spec {p : ℕ} (hp : p.Prime) :
    ∀ fuel m, 0 < m → m < 2 ^ fuel →
      let res := stripPow fuel m p
      m = res.2.1 * p ^ res.1 ∧ ¬ p ∣ res.2.1 ∧ 0 < res.2.1 ∧
      res.2.2 = ∑ j ∈ Finset.range (res.1 + 1), p ^ j
  | 0, m, hm0, hm => by omega
  | fuel + 1, m, hm0, hm => by
      simp only [stripPow]
      have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      simp only [hp1, ↓reduceIte]
      split_ifs with hmod
      · simp only [beq_iff_eq] at hmod
        have hpd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpd
        have hqpos : 0 < m / p := by
          match h0 : m / p with
          | 0 => rw [h0, mul_zero] at hmul; omega
          | _ + 1 => exact Nat.succ_pos _
        have hqlt : m / p < 2 ^ fuel := by
          have hp2 := hp.two_le
          have : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨h1, h2, h3, h4⟩ := stripPow_spec hp fuel (m / p) hqpos hqlt
        refine ⟨?_, h2, h3, ?_⟩
        · dsimp only
          rw [pow_succ]
          calc m = p * (m / p) := hmul.symm
            _ = p * ((stripPow fuel (m / p) p).2.1 * p ^ (stripPow fuel (m / p) p).1) := by rw [← h1]
            _ = (stripPow fuel (m / p) p).2.1 * (p ^ (stripPow fuel (m / p) p).1 * p) := by ring
        · dsimp only
          rw [h4]
          symm
          rw [Finset.sum_range_succ', pow_zero, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']
      · simp only [beq_iff_eq] at hmod
        refine ⟨by simp, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), hm0, by simp⟩

private def isPractAux : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => m == 1
  | fuel + 1, m, sig =>
      if m == 0 then false
      else if m == 1 then true
      else
        let p := m.minFac
        if p ≤ sig + 1 then
          let res := stripPow (fuel + 1) m p
          isPractAux fuel res.2.1 (sig * res.2.2)
        else false

private lemma isPractAux_spec :
    ∀ fuel m acc sig, 0 < m → m < 2 ^ fuel → IsPract acc → Nat.Coprime acc m →
      sig = ∑ d ∈ acc.divisors, d →
      isPractAux fuel m sig = true → IsPract (acc * m)
  | 0, m, acc, sig, hm0, hm, hacc, _, _, _ => by omega
  | fuel + 1, m, acc, sig, hm0, hm, hacc, hcop, hsig, haux => by
      simp only [isPractAux] at haux
      have hm_ne0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [hm_ne0, Bool.false_eq_true, ↓reduceIte] at haux
      by_cases hm1 : m = 1
      · subst hm1; simpa using hacc
      · have hm_ne1 : (m == 1) = false := beq_false_of_ne hm1
        simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte] at haux
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpd : p ∣ m := Nat.minFac_dvd m
        split_ifs at haux with hstep
        obtain ⟨hm_eq, hndvd, hr_pos, hsum_eq⟩ := stripPow_spec hp (fuel + 1) m hm0 hm
        set res := stripPow (fuel + 1) m p
        have hcop_p : Nat.Coprime acc p := hcop.coprime_dvd_right hpd
        have hacc' : IsPract (acc * p ^ res.1) := isPract_mul_prime_pow hacc hp hcop_p (hsig ▸ hstep)
        have hsig' : sig * res.2.2 = ∑ d ∈ (acc * p ^ res.1).divisors, d := by
          rw [sum_divisors_mul_prime_pow hacc.1 hp hcop_p, hsig, hsum_eq]
        have hcop_r1 : Nat.Coprime acc res.2.1 := hcop.coprime_dvd_right ⟨p ^ res.1, hm_eq⟩
        have hcop_r2 : Nat.Coprime (p ^ res.1) res.2.1 :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left res.1
        have hcop' : Nat.Coprime (acc * p ^ res.1) res.2.1 := hcop_r1.mul_left hcop_r2
        have hr_lt : res.2.1 < 2 ^ fuel := by
          have he_pos : 0 < res.1 := by
            by_contra he0; have : res.1 = 0 := by omega
            rw [this, pow_zero, mul_one] at hm_eq
            exact hndvd (hm_eq ▸ hpd)
          have hp2 : 2 ≤ p ^ res.1 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          have : 2 * res.2.1 ≤ res.2.1 * p ^ res.1 := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hfinal := isPractAux_spec fuel res.2.1 (acc * p ^ res.1) (sig * res.2.2) hr_pos hr_lt hacc' hcop' hsig' haux
        have heq_prod : acc * p ^ res.1 * res.2.1 = acc * m := by
          rw [hm_eq]; ring
        rwa [heq_prod] at hfinal

private def isPractFast (fuel m : ℕ) : Bool :=
  (0 < m) && isPractAux fuel m 1

private lemma isPractFast_spec (fuel m : ℕ) (hm : m < 2 ^ fuel) (h : isPractFast fuel m = true) : IsPract m := by
  simp only [isPractFast, Bool.and_eq_true, decide_eq_true_eq] at h
  have := isPractAux_spec fuel m 1 1 h.1 hm isPract_one (Nat.coprime_one_left m) (by simp) h.2
  simpa using this


private def wWords : Array ℕ := #[2085926829061363948815491083719367033503987521025222303234195481068638582951870591658373414912, 2094078951552589462488343723373323933978301572845464505627079303118427818976428120529679944704, 2114449315208856949197384700238510474926666905700996858613226936428538759490115246022421644288, 2085926832950507128106147173670828625027420872983562850554406906600632512021171215532136864768, 2142975772156399685148601501887022921329285352641999642336179260310148494836559834440043334656, 2090004883492865359102342458018182748077675852244817459780031634742742598730190934172596438016, 2110395132292736567650102682792934501986170974050968232965388753740238144801006543312766635008, 2106301167410629727131216055796277131589564540121229957781779079850535085966570599832057023488, 2090004887378203136313257847192174183293581940842405582562212796593803028945914162496996908032, 2110383200424183672743208043068367378556325614826653415843553328228772024407561183111747212288, 2094094865896165713416016805832712279251978781099544130045754606096797876605795425104787672064, 2090004879599916781353989173151061756827505460089301351029079434952687368599155973954637663232, 2085926832961889960883537882278009561120102451676058421705405802983162411193754455629866472448, 2094082941817259745216625684831152217269503561026527013363533468020414755080576166086968351744, 2090004879599927901013065534708517095217590054627942978819649829898369472109138821496505893888, 2085926844625480734083591124958768625335337557541450694602110079404243727294604560831791258624, 2448527190020681327032736699535974474036422432268971539625278306307657695630806402044266548224, 2114449315208856949200921845244541308441940390266419315805303557741504159385481389802176644096, 2134835589311980065983206524571667804097397976650929504419386477829813763721141746455480898560, 2094086912617365050133274395515974450808654794931202542767117447559046190627270270853463415808, 2126671562149566141330197654109415489927477837247122289012723956332268043834988834195083631616, 2085926829061408416596261001804544011902014394996424699852444904921314526661880391819436493824, 2094078955460704014061138910116865137917019440239954306340136601082102796784309301278178032640, 2114449319094239208666618499254550263713956617133819998257221507975073013334917536089538305024, 2085926836839628064460161332914375563749212796473429165984654536465217871319105808039078276096, 2106317081754183735118727327047195715777000944579578927881446414539759332841921611330679213056, 2090004879599916781353985600958128384476157573040343718404898030934515411992585635229243280384, 2098153027394405319298392322413102175803727603053598449185210319482641407009400035606456701952, 2094078951552589473343852089371717258076638271414002756167388047032472373426078957470759259136, 2090004887378192020272691064850606491210455103244366122114873720499046559456583562999621485568, 2085926840721171577349993886327778048500264575129370343984465058873510153275599431111364592640, 2155205945186189158252486662133449545715329485778930860721510946430218297707332515429171072000, 2102227103236187817134779665572519378508788764687403375227937848735501720791762278478233207808, 2098160984566210118821308729127003957477690251349023232316948470610579517638016462154528463872, 2118523383268603295527112569256486821688462691682117544872624213758079381485612874055955778560, 2114449311316030669606279221524108817916902782257352505628441421456509396751010220756040680448, 2147073719524934917595248533762825242321624694115736641661944984811805443750468244620441558016, 2106301179077992594089282467165912787747764472873684549028316528955585982020708381243314545664, 2090004899034194253967995919356336689413976194054212836270643834566051167153934662310995952640, 2122605439594261760131834556111695612160740418658617993275889677436620868537935163355530537984, 2106317085650904334255020803434985104833846699080057644434580031631890810942292249596177423360, 2090004887378192027513244210561786085490994641032402285154637635320109631855629164631671446528, 2098153023505306618644014536765167670161796132948361298301802501962258750086408303666494704640, 2094082930138480740781481057431002140651711821041585138832883499647254327524005812814829587456, 2102227103236198944030844471412842167844500838530959065149256319499757441776281334747274150912, 2085926832961878833987462733924865218955628401057615968225282198415737252406277479574953530368, 2094094865896165698938465065405558518319875532674398308501745769520118899020205153230331579392, 2102227099350850032683311171114085039475631579904423698306803634634421136447893013383492934656, 2085926879574560541523644875737914388782676668935199657169882353583678866103280500576677272576, 2118523383268614411567672449864900709631990429432111099535257869901561725189933056285829237760, 2090004887400968794631033767967277879370266717914741681918320699251941669016485366776538864640, 2171502252461500429963026578913348033185787290149337381564492436258687682568273007916443769856, 2130745599126643560166437434393711688314305748417150943781827212874576373527584519798774565888, 2297806451791672857880575263438769316153385463538746974579307738726072844005958888601572875264, 2098160984566187897599231028038164869135743019998765722979939230775544191286185927412719557632, 2106305161549221627885855512400564410671643170018373258484067798464452685420861091081128786944, 2090004879599950140331204676750303854807561067622556916523999193453236911811616981687944086528, 2098153027398188478437953917149977873159046889109617594174124887580387359837222573657789830144, 2094082941805876919676240604106149568585652577529626447480725841347460567792612203711919299584, 2102227103236187817134779665569228369394137373137042044019261016398716357459881629790909760512, 2085926844606509361801452028166711510052669674813797409485008446655041579764218414904622715904, 2094082930138591908424154367311177950663823266239910788135378465485708389762221778430286892032, 2114449334681077173619763432158355438409783362425351004488900024929186803392937243454382029824, 2085926832950496033776597123312854604132425717309997758613595891791661425981492384900967306240, 2094086955356036214933506230449190177890669904376827704516711125264085754064642093005454449664, 2187794561655923420991830196663609031135383673191115951171354739278104794559222797452112313344, 10429626203706757311947505832013953784578136617906675086514197973121220981745251504253596347392, 2118523406588218552596121645576321702385217729799802178876541751207843220844846502842017528836, 2090004887393369128230210150539525039686323906587534908021271746689066137549325453391929803776, 2244827574862270877714497696870674929081400732046141045045554467313183247035235190949176941568, 18842588748974811897793103267836706352276492517320860356040598107174008379856412382558297263104, 2090028751115286694045913855121203902179182988688199141960977936033797729182176786098698587138, 10441852386471832049016360660444656481934703371301334988412144234918174623774817265766767793152, 2094078963220096809025776691164739183679359557599105233347882413488266227163385477332656462852, 2163362054041570069478109108170124101338141743618195285871502304146202600849102323283650423808, 2085926832954345863833580487391276868520312910841086611412292462527471545416212311114682211328, 2130761513470186441257832460189868676829902729258497811027267829365310664532017316930034600960, 2114449315216456626457264100400484965694310778121625031238838002437521294316470765231116655616, 10478519045690561124186050407598105030792777711822096592044165207007077862371170934069936528384, 2142975772156399685145060906011116141953150048983479452478326493006161378354073497765805034500, 2102239039009138807955303957684752299040216440785260021313217900492437632495016639314358436864, 2098160984566187879506717135257380410188640696063159116339456238875459270588145010911479880704, 18793699885542739753089909079614524181579133681883991087275218183345394731123788819560228981760, 2102250978636884398237588997366845438680377533741476142908225339699595523679395378789517106178, 2110375266568299913951828416419552013487045929256536326488605279231945182934465143230953427968, 2094094877574933580096037454471365465629101191090539762276626365710402421495213195813422375936, 2090004887378214259594370802755100619359462192487984494688785388614009523898572081879219962880, 2085926832950562715545986662776913436385127519353563077260960909734080784017965798026270223360, 35493324798118714622094424839589866758095477044049951170562511027980548129915777370716427521024, 2090004887378203136316795002318061245637785650161522464658475814398398507090186642451035325442, 2269279963769027527196068654570929306593892519638361356667863948473113507026902409439466232832, 2106301167410607495050061785847715443721501091214733125245404311208907992948363685908034096128, 2090004887378180900613621514036481751004066944262097350700268368662177201017597716472820415488, 1738921502980542018771656099285916996235194592611304144962977066390528]
private def wVal (n : ℕ) : ℕ := (wWords[n / 32]! >>> (10 * (n % 32))) % 1024

private def okOne (n : ℕ) : Bool :=
  let k := wVal n
  (k < n) && (k ≤ 250) && isPractFast 24 (n + k ^ 3)

private lemma c0 : (List.range 1000).all (fun j => okOne (1 + j)) = true := by decide +kernel
private lemma c1 : (List.range 1000).all (fun j => okOne (1001 + j)) = true := by decide +kernel
private lemma c2 : (List.range 1000).all (fun j => okOne (2001 + j)) = true := by decide +kernel

private lemma okAll (n : ℕ) (h1 : 0 < n) (h2 : n ≤ 3000) : okOne n = true := by
  by_cases h0 : n < 1001
  · have := List.all_eq_true.mp c0 (n - 1) (List.mem_range.mpr (by omega))
    rwa [show 1 + (n - 1) = n by omega] at this
  · by_cases h1' : n < 2001
    · have := List.all_eq_true.mp c1 (n - 1001) (List.mem_range.mpr (by omega))
      rwa [show 1001 + (n - 1001) = n by omega] at this
    · have := List.all_eq_true.mp c2 (n - 2001) (List.mem_range.mpr (by omega))
      rwa [show 2001 + (n - 2001) = n by omega] at this

end OeisA210531R1H1

theorem OMA.solution : OMA.R_oeis_a210531_R1.H1 := by
  intro n hgt hle
  have h := OeisA210531R1H1.okAll n hgt hle
  simp only [OeisA210531R1H1.okOne, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hkn, hkle⟩, hpr⟩
  set k := OeisA210531R1H1.wVal n
  have hlt : n + k ^ 3 < 2 ^ 24 := by
    have : k ^ 3 ≤ 250 ^ 3 := Nat.pow_le_pow_left hkle 3
    omega
  exact ⟨k, hkn, OeisA210531R1H1.isPractFast_spec 24 (n + k ^ 3) hlt hpr⟩
