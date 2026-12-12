import OMAStatements.S_oeis_a238701

/-!
For a fixed eligible quotient `q`, Bertrand's postulate gives a prime in the
required interval whenever `q*m+2 ≤ n ≤ (q+2)*m+1`. The four quotients
2, 3, 5, and 7 therefore cover the whole initial band for every denominator.
A checked table covers the remaining small pairs.
-/

namespace OMA.R_oeis_a238701_R1

private def admissible (m n : ℕ) : Prop :=
  (m = 1 ∧ 2 ∣ n) ∨ (m = 3 ∧ n % 6 ≠ 1) ∨ m = 2 ∨ 4 ≤ m

private instance (m n : ℕ) : Decidable (admissible m n) := by
  unfold admissible
  infer_instance

private def hit (m n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ p < n ∧ q = (n - p) / m ∧ q.Prime ∧ (q ^ 2 - 2).Prime

private theorem slot {m n l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hn : l + 2 ≤ n) (hu : n ≤ l + 2 * m + 1) :
    ∃ p, p.Prime ∧ p < n ∧ l ≤ n - p ∧ n - p < l + m := by
  let x := n - (l + m)
  by_cases hx : x ≤ 1
  · exact ⟨2, Nat.prime_two, by omega, by omega, by dsimp [x] at hx; omega⟩
  obtain ⟨p, hp, hxp, hpx⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have hstrict : p < 2 * x := by
    by_contra! h
    have he : p = 2 * x := by omega
    have htwo : 2 ∣ p := ⟨x, he⟩
    have htwo' := (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp htwo
    omega
  dsimp [x] at hxp hstrict
  exact ⟨p, hp, by omega, by omega, by omega⟩

private theorem band_q {m n q : ℕ} (hm : 0 < m) (hq : q.Prime) (hq' : (q^2-2).Prime)
    (hl : q*m + 2 ≤ n) (hu : n ≤ (q+2)*m+1) : hit m n := by
  have hlm : 0 < q*m := Nat.mul_pos hq.pos hm
  have hb : n ≤ q*m + 2*m+1 := by rw [Nat.add_mul] at hu; exact hu
  obtain ⟨p, hp, hpn, hlo, hhi⟩ := slot hm hlm hl hb
  have hle := (Nat.le_div_iff_mul_le hm).mpr hlo
  have hlt := (Nat.div_lt_iff_lt_mul hm).mpr (show n-p < (q+1)*m by rw [Nat.add_mul, one_mul]; exact hhi)
  exact ⟨p, q, hp, hpn, by omega, hq, hq'⟩

/-- The four eligible quotients cover all ratios up to nine, including both endpoints. -/
theorem initial_band {m n : ℕ} (hm : 0 < m) (hn : 2*m+1 < n) (hb : n ≤ 9*m+1) : hit m n := by
  by_cases h4 : n ≤ 4*m+1
  · exact band_q (q := 2) hm Nat.prime_two (by decide) (by omega) (by omega)
  by_cases h5 : n ≤ 5*m+1
  · exact band_q (q := 3) hm Nat.prime_three (by decide) (by omega) (by omega)
  by_cases h7 : n ≤ 7*m+1
  · exact band_q (q := 5) hm (by decide) (by decide) (by omega) (by omega)
  exact band_q (q := 7) hm (by decide) (by decide) (by omega) (by omega)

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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker64_checked :
    ((List.range 64).all fun j => decide ((j + 1) ∣ blocker64)) = true := by decide

private theorem div_blocker64 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 64) : d ∣ blocker64 := by
  have h := List.all_eq_true.mp blocker64_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker64_dvd : blocker64 ∣ (64 : ℕ).factorial := by decide

private def blocker256 : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker256_checked :
    ((List.range 256).all fun j => decide ((j + 1) ∣ blocker256)) = true := by decide

private theorem div_blocker256 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 256) : d ∣ blocker256 := by
  have h := List.all_eq_true.mp blocker256_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem blocker256_dvd : blocker256 ∣ (256 : ℕ).factorial := by decide

private def ordTest (p : ℕ) : Bool :=
  if p ≤ 64 then decide p.Prime
  else if p < 4096 then gcdTest 64 blocker64 p
  else gcdTest 256 blocker256 p

private theorem ordTest_spec {p : ℕ} (hp : p < 65536) : ordTest p = true ↔ p.Prime := by
  unfold ordTest
  split_ifs
  · exact decide_eq_true_iff
  · exact gcdTest_spec (by decide) div_blocker64 blocker64_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker256 blocker256_dvd (by omega) (by omega)

private def words : Array ℕ := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1280,
  0,
  1792,
  0,
  768,
  0,
  1280,
  0,
  329472,
  458752,
  459520,
  851968,
  853248,
  720896,
  722688,
  851968,
  136960,
  117571584,
  117639936,
  327680,
  184877824,
  185008128,
  185009408,
  220004352,
  220006144,
  720896,
  30350709504,
  47530704896,
  47529984768,
  47278325760,
  47278392576,
  55834902528,
  55885235968,
  73098788864,
  73098789632,
  12167762214912,
  12167762216192,
  12176233005056,
  12176417555200,
  14392620810240,
  14392620811520,
  18790702841856,
  18700508530432,
  18700288720896,
  3114925317754112,
  3117124341137408,
  3117128636107520,
  3684484976541696,
  3684484973202688,
  4810393436422144,
  4810393486824192,
  4825803863162880,
  4817007770141440,
  798013492174454784,
  798013492174456064,
  943224901817139200,
  943224902001690368,
  1231455295332089856,
  1231455295332095744,
  1233144145226039296,
  1233145244737669888,
  1377262640210837504,
  204291447451301118720,
  241473168191073091584,
  241473168191072109824,
  315260711833943801856,
  315260711743749555968,
  315694746157518749696,
  315684894533719757568,
  352578384880162242560,
  352578384884457212672,
  61817129642891659509760,
  61817129642891659513088,
  80706739689566180671488,
  80706739971041643932416,
  80817853346214285475840,
  80817853346214284759296,
  90262586879301122129920,
  90262586879301122200320,
  109152053936688166404096,
  15825187708926867487916800,
  20660925358906136003543040,
  20660925358864354561688832,
  20689370238788964679221248,
  20689370238788964676929280,
  23107221879114444591726592,
  23107221879114444776350976,
  27942925157572978655166464,
  27942925229630572693097216,
  5289197610857116913205968896,
  5289197610857118012717600000,
  5296479500118946507173986304,
  5296479500118946507459209984,
  5915449556943357178523877376,
  5915448800626850156432261888,
  7153388839913923679271845888,
  7153388839913923679271847168,
  7155825581163199612549791744,
  1354034588323656938703182824192,
  1355898751937790929586013405184,
  1355898751937790929586013406464,
  1514355086411053137765550194688,
  1514355086429499881839259748096,
  1831267755413062455877338726400,
  1831267755413052604253204188416,
  1831891561173155473647159672832,
  1831891561173155473479655951104,
  347110080495963362028115426344960,
  347110080495963362028115426348288,
  387674902121118774450832387538944,
  387674902121118774732311843771136,
  468804545371465629019087369469952,
  468804545371465628944320577016064,
  468964239636607230539035979153408,
  468964239636607230539035979223808,
  591134073487157902037160743469056,
  88860180668583949953538468270654208,
  99244775004633106912091248339124224,
  99244775004633106912091248339124992,
  120013963676721975232177665814626304,
  120013963615066758431759010137179392,
  120054845346943008297014674447859712,
  120054845346943008297014674498192128,
  151330322812684051177260399293431808,
  151330322812684051177260399293433088,
  25406662401182420109611802827623694336,
  25406662401182420109611802827623696128,
  30723574701234752547751438838469296128,
  30723574701234752547751438838653848832,
  30734040426447146905511756379108605952,
  30734040426448355831403428602321240832,
  38740562657680462527381947567957409792,
  38740562657680462527381947567948563712,
  38740603204861461012155402306902425600,
  6504105574702692266816272943510548842240,
  7865235123516089370980019708441487802368,
  7865235123516089370980019708441487806720,
  7867914349170462345529913906579915603968,
  7867914349170462345529913906455361555200,
  9917584040365262661309391970387330138112,
  9917584040365262661309391971487026318592,
  9917594424958984566705109211718976471040,
  9917594424958984565948792704701179827968,
  2013500191624790547912082257028071750959104,
  2013500191624790857397092078373140475744512,
  2014186073392786322000711677447597980057600,
  2014186073387636491437284495504017908503296,
  2538901514333505377112497120725829942312960,
  2538901514333505377112497120725829942320384,
  2538904172789498184884282214285374412488704,
  2538904172789498184884300661029448122046208,
  2538909489742046151027577327688855247716352,
  515456049055946378406349097598601170271151360,
  515631634788553058881297131225940926198644736,
  515631634788553058881297131225940926198659840,
  649958787670695335157835979488702011038826496,
  649958787670695335157835979488702011038833920,
  649959468235429177037199647487197205595357184,
  649959468235429256265362161751534799625854720,
  649960829373963336194596952344355776434601984,
  649960829373963336194596952344355776434612480,
  132001698505869582596381320912146324348626468864,
  132001698505869582596381320912146238496525200128,
  166389449643698005323172829325875006903013408768,
  166389449643698005323172829325858962830129431296,
  166389623868269868845527868373046215348073988096,
  166389623868269868845527868373046215352201184512,
  166389972320092821223974751027281615278263566336,
  166389972320092821223974751027281615278261274368,
  177897158892204192582262525582479408770813394944,
  33792434817502971311267013682779355574625036872448,
  42595699108787057832790342307021119024201430532096,
  42595699108786689199995795937911163782909307194112,
  42595743710277086301967211461183240201814847979520,
  42595743710277086301967211461183240201814847982848,
  42595832913943762111166533324279910488877627146240,
  42595832913943762111166533324279910488877677493504,
  45541672676404273178887584640390888294111880347648,
  45541672676404273178887584640390888294047455842560,
  10904498971849486805072472917693109453240883544391680,
  10904498971849486805072472856037892652895895146009344,
  10904510389831036428160060851047078911952384017498112,
  10904510389831036428160060851047078911952388497015552,
  10904533225969705424930492288154317725697497082429440,
  10904533225969705424930492288154317725697497082430720,
  11658668205159493886942378246682345538166534435962880,
  11658668205159493892134675105217173166697030765184768,
  13903568974045066292692156189330511217093711829729280,
  2791551736793468622067196142899265906526058371072736512,
  2791554659796745325577699801112106477532405378223374336,
  2791554659796745325577699801113315403352020007398083328,
  2791560505848244588750930090558889770768323497697280000,
  2791560505848244588750930090558889770768323497697283328,
  2984619060520856636768306937842147282991946725546196992,
  2984619060520856636768306937842147282991946725932090112,
  3559313657355564529781912094958472153988583187726270464,
  3559313657355564529781912094958472153988583187724505344,
  714637992907966830904085412886706637617162945183373983744,
  714637992907966803341213692290691097083819743210148926208,
  714639489497150614708243775269085887172739770115661561856,
  714639489497150614709573003264870803045715634770466392320,
  764062479493339299004659203537725492907096277991939309568,
  764062479493339299004659203537725492907096236210497454848,
  911184296283024519616162892945700830819408567238245285888,
  911184296283024519616162892945700830819408567238242993408,
  911375858225766560199965782046085934010006515313274912768,
  182947326184439508711437859055068412000978314404770326185728,
  182947709311270564944071296661801776158273998891671965990912,
  182947709311270564944071296661801776158273998891671965998336,
  195599994750294868122932768044503679643125677141877791850496,
  195599994750294868122932768044503989128135498488046028262144,
  233263179848454277020028271654833328278302189760378590789632,
  233263179848454277020028271654833328278302177094004823362816,
  233312219705796239408120692262571511489726346078151401734144,
  233312219705796239408460974629492449953189720685583169946368,
  46834613583685264625680196938053560058041854085783548297281536,
  46834613583685264625680196938053560058041854085783548297282816,
  50073598656075486239468738928937705858774089970817674203561984,
  50073598656075486239468738928932556028210662789155569108715264,
  59715374041204296857290020114956326755343916861630485701394432,
  59715374041204296857290020114956326755343916861630485701404928,
  59727928244683839407047646695694112711061197986443444291305472,
  59727928244683839407047646695694112711059777587149768655833856,
  59753036844683940668911247244313576772626412334165426989498368,
  11989661077423427744173867026924695539451568202276025093584651008,
  12818841255955324477303559551998282462058801750000551978249682944,
  12818841255955324477303559551998282462058801750000551978249684224,
  15287135754548299995465459089155865747147004305106491363911598080,
  15287135754548299995465546201441797507393650929005993896573732608,
  15290349630639062888203671472211562788268267469679103422528684032,
  15290349630639062888203671472211562867496430002390186189780353792,
  15296777432239088811240754573787735205787035088487627903586861056,
  15296777432239088811240754573787735205787035088487627903586862336,
  3281623361524563066732064843816410068648388818173696017855883968512,
  3281623361524563066732064843816410068648388818173696017559531226880,
  3913506753164364799381511126689880857314727380764098031335565230080,
  3913506753164364799381511126689880857314727380764098031337360401664,
  3914329505443600099380072469246604202475369342854863175471285862400,
  3914329505443600099380072469246604202475369342854863175474406427392,
  3915975022653206735677521141754359153186077413698159769580864864256,
  3915975022653206735677521141754359153186077413698159769580864867584,
  4337233868618311448730931087962213114825207947571065167688087044096,
  840095580550288145083408421086315962528199826582047084730262198624000,
  1001857728810077388641666713755646312798291888907380523330758087606272,
  1001857728810077388641666713755646312798291888907380523330758085054720
]

private def witness (m n : ℕ) : ℕ := (words[n]! / 256^m) % 256

private def checkPair (m n : ℕ) : Bool :=
  if 0 < m ∧ 9*m+1 < n ∧ n ≤ 256 ∧ admissible m n then
    let p := witness m n
    let q := (n-p)/m
    decide (p < n ∧ q^2-2 < 65536) && ordTest p && ordTest q && ordTest (q^2-2)
  else true

private def checkRow (n : ℕ) : Bool :=
  (List.range (n/9 + 1)).all fun m => checkPair m n

private def checkBlock (j : ℕ) : Bool :=
  (List.range 8).all fun i => checkRow (8*j+i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked0 : checkBlock 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked1 : checkBlock 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked2 : checkBlock 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked3 : checkBlock 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked4 : checkBlock 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked5 : checkBlock 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked6 : checkBlock 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked7 : checkBlock 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked8 : checkBlock 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked9 : checkBlock 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked10 : checkBlock 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked11 : checkBlock 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked12 : checkBlock 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked13 : checkBlock 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked14 : checkBlock 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked15 : checkBlock 15 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked16 : checkBlock 16 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked17 : checkBlock 17 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked18 : checkBlock 18 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked19 : checkBlock 19 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked20 : checkBlock 20 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked21 : checkBlock 21 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked22 : checkBlock 22 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked23 : checkBlock 23 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked24 : checkBlock 24 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked25 : checkBlock 25 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked26 : checkBlock 26 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked27 : checkBlock 27 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked28 : checkBlock 28 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked29 : checkBlock 29 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked30 : checkBlock 30 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked31 : checkBlock 31 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked32 : checkBlock 32 = true := by decide

private theorem checked (j : ℕ) (hj : j < 33) : checkBlock j = true := by
  interval_cases j
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32

private theorem finite_exterior {m n : ℕ} (hm : 0 < m) (hn : 9*m+1 < n)
    (hb : n ≤ 256) (ha : admissible m n) : hit m n := by
  have hrow := List.all_eq_true.mp (checked (n / 8) (by omega)) (n % 8)
    (List.mem_range.mpr (by omega))
  have he : 8 * (n / 8) + n % 8 = n := by omega
  rw [he] at hrow
  have hc := List.all_eq_true.mp hrow m (List.mem_range.mpr (by omega))
  rw [checkPair, if_pos ⟨hm, hn, hb, ha⟩] at hc
  dsimp only at hc
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpn, hz⟩, hp⟩, hq⟩, ht⟩ := hc
  let p := witness m n
  let q := (n-p)/m
  have hqle : q ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  exact ⟨p, q, (ordTest_spec (by omega)).mp hp, hpn, rfl,
    (ordTest_spec (by omega)).mp hq, (ordTest_spec hz).mp ht⟩

/-- For the small denominators, the original parity conditions remain in the large-input tail. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → m ≤ 3 → 256 < n → admissible m n → hit m n

/-- For the remaining denominators only ratios strictly above the Bertrand band have to be covered. -/
def H2 : Prop := ∀ m n : ℕ, 4 ≤ m → 256 < n → 9*m+1 < n → hit m n

/-- Combine the uniform band, the checked finite exterior, and both remaining regions. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238701.main := by
  intro h₁ h₂ m n hm hn ha
  by_cases hb : n ≤ 9*m+1
  · exact initial_band hm hn hb
  by_cases hsmall : n ≤ 256
  · exact finite_exterior hm (by omega) hsmall ha
  by_cases hs : m ≤ 3
  · exact h₁ m n hm hs (by omega) ha
  exact h₂ m n (by omega) (by omega) (by omega)

end OMA.R_oeis_a238701_R1
