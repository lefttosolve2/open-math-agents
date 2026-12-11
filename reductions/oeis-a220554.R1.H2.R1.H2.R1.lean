import OMAReductions.R_oeis_a220554_R1_H2_R1

/-!
Certify the Sophie Germain prime and prime sum-of-squares witnesses for
1139 ≤ n ≤ 8192. The two smallest choices provide explicit prime-value
subcases beyond this interval.
-/

namespace OMA.R_oeis_a220554_R1_H2_R1_H2_R1

private def blocker : ℕ :=
  25911599131001104671958831513377464979619031798531255354144623569333893202382722993426691295560983885561703901561020159755422525679293934998917902548266357013695665561263850436416687963418273124558165897109559199190939058140823078117449032807934840391052407620253548272002816589704477813853023250151649828608123551924290089417675741474942737578831592380283853917109449576555021403591835693886215489344378191785358370587682182763269501158782019993849740005797374733124851124125453541250685547838025468797499140385007731332367180816687406076548008565546805941253759644058047235294162080948015594844618143214977644951793889686646406778354869327072456042397930417380016751279480936790846987748469371279378159725701681203549643632564348607936175218537529804751363653823038635389103791601115440875927270559602293136155694023782518500063465964804950230564184367709190317535787117963682542703421137786419905135931019022290582014710872646660062904251174204386459772485513033538649229037129848567478189019592734915299984230151128315699177389701580197381104296764606857274433429888669357853037085529847180812368626138040477404183598929323421625999514700515480311614732253563529391510655151635956721928969717809457711401373012319064998009135653899337066231475543262873269882243589313426730120330568390438476539185583963755733195840265919952375836771466570676755240361961729322115217150130477725320106773776496333262342682402199896034640968861787884124830489426449336041456743428856960815239118253465282810872732492582957390702505447045235772764081418846727501051285098734293429966515702360856000906342589690537142492043682426636213321073586052989862103572740778659076277267837688378911440352218448908262695084674360289797784304106435192319804459348647503603110226662143480934449647151960671845946153560429987970876881769785324281461018851677242922566069502289153277244975628248710900601632153013401696039572106613130789436017952208536697772762419439039174961605872058301215356354065762402560710561487540006598602350565130212545714960857280565988818522561410773307467425367272845390885117674284013674548760955368708034721418346303792839056592297104562876552621725273123094977387072049114836682297892612869382752569835462693473897834263763225604585857777128969977499135603937970986768334323471989624195115350737828569202788923172512126551243275531253387473474031132590950209165381422771402662923376360684548396525211072607654319089669587734010859439216332824740765785122727041565242398645525611627494306217217478750830812543611983823588040011092193584746037064666688858779506144697574581998367132319538150267933918535581134841550945075744040738961621209331803385159452320233492466108375198836153664066966193881761036708602738282048029662232081038216105887448728624243278603474458540036656563910932647460427753054682210969114768343598855846607099381548204636665722910727663586415947466489565981064629673499493791211907011827294654027105214061331858567100195063204858103824395614273247972549457085119768133950674604624778066417270475296447429559204604563317745526897350073559505258414280010143799059070613153528942643997153297832834513070585302659957359315320498477954662441018021542969676851370338554796710823461755546844852290243931410199091157814431167085868240287113569912998646698318588864155895963625391380203709154611064074872471267027259856477045381159932427897039057244834844359656745856851212092527084227172168976626556489755001141303376626146913831051270339178046159095488816181951069060921299186089754556206885471341700031132507278840821280619781070953590817805966079982677386328009010507451295161023544332617015993953077361942483922479794374665495148491834917637409442412874443514160572561596689237435490540956638883706267677791699322831143327328220507766799892417031959915439317954994980634852124649709015834139963377469626688974415638084556352119090534110972181388761730705410019514338151366066920985666189403803895498483360305007519237452410213377837396854327712875924642312693315964678552327083694132680173434399159661047219469055713889829392889623890773184983056925528886095872567581019742397276509125606566497642339374856161738613924903725878982742564826020863884642189536758425185452808904627523552035324643888911351056835830182572382381281716901148783259078518853852766503682860261650925945004376187604606882400932139276323182438581904900472839618635922946463317529882978572535973597050713452868885746963090636789220047021622301132534575476722935924877042880135980873913919831164111687365992737517089452577303271726409595599791150529083483645540796980625874972798062546762558647661443299805172309477005259321638661820961365975634081843560213421121595807646097811296314263836903756948929847186406640954944505786950824658316140390515625

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides0 (i : Fin 512) : 4 * (0 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (0 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock0 {d : ℕ} (hl : 0 ≤ d) (hu : d < 512) :
    4 * d + 1 ∣ blocker := by
  have h := divides0 ⟨d - 0, by omega⟩
  simpa only [show 0 + (d - 0) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides1 (i : Fin 512) : 4 * (512 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (512 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock1 {d : ℕ} (hl : 512 ≤ d) (hu : d < 1024) :
    4 * d + 1 ∣ blocker := by
  have h := divides1 ⟨d - 512, by omega⟩
  simpa only [show 512 + (d - 512) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides2 (i : Fin 512) : 4 * (1024 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (1024 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock2 {d : ℕ} (hl : 1024 ≤ d) (hu : d < 1536) :
    4 * d + 1 ∣ blocker := by
  have h := divides2 ⟨d - 1024, by omega⟩
  simpa only [show 1024 + (d - 1024) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides3 (i : Fin 512) : 4 * (1536 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (1536 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock3 {d : ℕ} (hl : 1536 ≤ d) (hu : d < 2048) :
    4 * d + 1 ∣ blocker := by
  have h := divides3 ⟨d - 1536, by omega⟩
  simpa only [show 1536 + (d - 1536) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides4 (i : Fin 512) : 4 * (2048 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (2048 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock4 {d : ℕ} (hl : 2048 ≤ d) (hu : d < 2560) :
    4 * d + 1 ∣ blocker := by
  have h := divides4 ⟨d - 2048, by omega⟩
  simpa only [show 2048 + (d - 2048) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides5 (i : Fin 512) : 4 * (2560 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (2560 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock5 {d : ℕ} (hl : 2560 ≤ d) (hu : d < 3072) :
    4 * d + 1 ∣ blocker := by
  have h := divides5 ⟨d - 2560, by omega⟩
  simpa only [show 2560 + (d - 2560) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides6 (i : Fin 512) : 4 * (3072 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 512, 4 * (3072 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock6 {d : ℕ} (hl : 3072 ≤ d) (hu : d < 3584) :
    4 * d + 1 ∣ blocker := by
  have h := divides6 ⟨d - 3072, by omega⟩
  simpa only [show 3072 + (d - 3072) = d by omega] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem divides7 (i : Fin 511) : 4 * (3584 + i.val) + 1 ∣ blocker :=
  (by decide +kernel : ∀ j : Fin 511, 4 * (3584 + j.val) + 1 ∣ blocker) i

private theorem divisorBlock7 {d : ℕ} (hl : 3584 ≤ d) (hu : d < 4095) :
    4 * d + 1 ∣ blocker := by
  have h := divides7 ⟨d - 3584, by omega⟩
  simpa only [show 3584 + (d - 3584) = d by omega] using h

private theorem blocker_dvd_index {d : ℕ} (hu : d < 4095) : 4 * d + 1 ∣ blocker := by
  by_cases h4 : d < 2048
  · by_cases h2 : d < 1024
    · by_cases h1 : d < 512
      · exact divisorBlock0 (by omega) (by omega)
      · exact divisorBlock1 (by omega) (by omega)
    · by_cases h3 : d < 1536
      · exact divisorBlock2 (by omega) (by omega)
      · exact divisorBlock3 (by omega) (by omega)
  · by_cases h6 : d < 3072
    · by_cases h5 : d < 2560
      · exact divisorBlock4 (by omega) (by omega)
      · exact divisorBlock5 (by omega) (by omega)
    · by_cases h7 : d < 3584
      · exact divisorBlock6 (by omega) (by omega)
      · exact divisorBlock7 (by omega) (by omega)

private theorem prime_norm {x y : ℕ} (hc : x.Coprime y)
    (ho : (x ^ 2 + y ^ 2) % 2 = 1) (hl : 1 < x ^ 2 + y ^ 2)
    (hu : x ^ 2 + y ^ 2 < 16381 ^ 2) (hg : (x ^ 2 + y ^ 2).gcd blocker = 1) :
    (x ^ 2 + y ^ 2).Prime := by
  let z := x ^ 2 + y ^ 2
  change z % 2 = 1 at ho
  change 1 < z at hl
  change z < 16381 ^ 2 at hu
  change z.gcd blocker = 1 at hg
  change z.Prime
  by_contra hnp
  have hpos : 0 < z := by omega
  have hfac := Nat.minFac_sq_le_self hpos hnp
  have hprime := Nat.minFac_prime (by omega : z ≠ 1)
  have hbound : z.minFac ≤ 16380 := by
    by_contra! hgt
    have hpow := Nat.pow_le_pow_left (show 16381 ≤ z.minFac by omega) 2
    omega
  have hdvd := Nat.minFac_dvd z
  have hne : z.minFac ≠ 2 := by
    intro he
    rw [he] at hdvd
    exact (by omega : ¬ 2 ∣ z) hdvd
  have hodd := hprime.odd_of_ne_two hne
  have hex : IsSquare (-1 : ZMod z) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
  have hmod := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hpos.ne'⟩) hex
  obtain ⟨t, ht⟩ := hodd
  have hrepr : 4 * (z.minFac / 4) + 1 = z.minFac := by omega
  have hblock := blocker_dvd_index (d := z.minFac / 4) (by omega)
  rw [hrepr] at hblock
  have hd := Nat.dvd_gcd hdvd hblock
  rw [hg] at hd
  exact hprime.ne_one (Nat.dvd_one.mp hd)

private def valid (n p : ℕ) : Bool :=
  let x := p - 1
  let y := 2 * n - p
  let z := x ^ 2 + y ^ 2
  decide (p < 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧ x.Coprime y ∧
    z % 2 = 1 ∧ 1 < z ∧ z < 16381 ^ 2 ∧ z.gcd blocker = 1)

private theorem valid_sound {n p : ℕ} (h : valid n p = true) :
    ∃ q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
  let x := p - 1
  let y := 2 * n - p
  let z := x ^ 2 + y ^ 2
  obtain ⟨hpn, hp, hs, hc, ho, hl, hu, hg⟩ : p < 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      x.Coprime y ∧ z % 2 = 1 ∧ 1 < z ∧ z < 16381 ^ 2 ∧ z.gcd blocker = 1 := of_decide_eq_true h
  exact ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, hp, hs, prime_norm hc ho hl hu hg⟩

private def checkBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => valid n p && checkBlock (n + 1) ps

private theorem witness_of_block {ps : List ℕ} {n m : ℕ} (h : checkBlock n ps = true)
    (hl : n ≤ m) (hu : m < n + ps.length) : ∃ p, valid m p = true := by
  induction ps generalizing n with
  | nil => simp at hu; omega
  | cons p ps ih =>
    have hc : valid n p = true ∧ checkBlock (n + 1) ps = true := Bool.and_eq_true_iff.mp h
    by_cases hm : m = n
    · subst m
      exact ⟨p, hc.1⟩
    · simp only [List.length_cons] at hu
      exact ih hc.2 (by omega) (by omega)

private def block0 : List ℕ := [
  251, 3, 29, 29, 3, 2, 83, 11, 41, 2, 53, 173, 41, 5, 2, 23,
  3, 2, 41, 2, 251, 11, 2, 29, 173, 2, 5, 2, 5, 3, 2, 53,
  29, 11, 5, 11, 53, 11, 11, 2, 23, 11, 2, 29, 233, 3, 3, 131,
  5, 23, 3, 3, 2, 131, 23, 41, 53, 131, 11, 5, 53, 41, 89, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check0 : checkBlock 1139 block0 = true := by decide +kernel

private theorem covers0 {n : ℕ} (hl : 1139 ≤ n) (hu : n < 1203) :
    ∃ p, valid n p = true :=
  witness_of_block check0 hl (by exact hu)

private def block1 : List ℕ := [
  2, 2, 3, 89, 5, 3, 23, 11, 2, 11, 23, 3, 23, 2, 41, 3,
  23, 41, 89, 131, 3, 83, 11, 29, 131, 2, 2, 53, 2, 5, 2, 3,
  23, 2, 5, 83, 11, 3, 131, 5, 83, 3, 3, 29, 89, 5, 2, 3,
  89, 5, 53, 131, 11, 89, 5, 23, 2, 41, 251, 5, 5, 23, 3, 239]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check1 : checkBlock 1203 block1 = true := by decide +kernel

private theorem covers1 {n : ℕ} (hl : 1203 ≤ n) (hu : n < 1267) :
    ∃ p, valid n p = true :=
  witness_of_block check1 hl (by exact hu)

private def block2 : List ℕ := [
  179, 2, 2, 5, 641, 41, 3, 113, 131, 2, 41, 23, 83, 53, 11, 5,
  3, 83, 3, 2, 359, 29, 2, 5, 11, 131, 3, 41, 3, 11, 11, 2,
  3, 41, 2, 5, 2, 41, 3, 11, 5, 29, 53, 5, 131, 131, 2, 11,
  5, 11, 11, 3, 173, 3, 11, 41, 5, 2, 11, 239, 419, 2, 11, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check2 : checkBlock 1267 block2 = true := by decide +kernel

private theorem covers2 {n : ℕ} (hl : 1267 ≤ n) (hu : n < 1331) :
    ∃ p, valid n p = true :=
  witness_of_block check2 hl (by exact hu)

private def block3 : List ℕ := [
  11, 11, 2, 2, 5, 11, 281, 53, 2, 11, 11, 131, 2, 3, 3, 11,
  11, 3, 23, 5, 2, 5, 3, 2, 5, 131, 131, 23, 11, 3, 11, 11,
  113, 11, 23, 2, 29, 233, 2, 11, 191, 29, 29, 2, 83, 41, 89, 2,
  41, 3, 2, 5, 5, 2, 83, 2, 5, 3, 2, 3, 2, 5, 29, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check3 : checkBlock 1331 block3 = true := by decide +kernel

private theorem covers3 {n : ℕ} (hl : 1331 ≤ n) (hu : n < 1395) :
    ∃ p, valid n p = true :=
  witness_of_block check3 hl (by exact hu)

private def block4 : List ℕ := [
  5, 29, 11, 2, 53, 23, 29, 29, 2, 53, 3, 11, 11, 23, 3, 173,
  179, 5, 2, 3, 23, 131, 5, 2, 2, 53, 29, 5, 3, 41, 131, 2,
  5, 5, 11, 113, 29, 11, 2, 41, 23, 11, 5, 53, 2, 83, 29, 11,
  2, 3, 3, 2, 29, 23, 2, 11, 2, 179, 3, 251, 3, 239, 131, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check4 : checkBlock 1395 block4 = true := by decide +kernel

private theorem covers4 {n : ℕ} (hl : 1395 ≤ n) (hu : n < 1459) :
    ∃ p, valid n p = true :=
  witness_of_block check4 hl (by exact hu)

private def block5 : List ℕ := [
  2, 3, 11, 29, 2, 2, 41, 89, 41, 2, 83, 3, 29, 89, 2, 3,
  11, 11, 5, 29, 3, 3, 2, 41, 2, 3, 11, 11, 11, 2, 11, 5,
  251, 659, 23, 2, 5, 29, 5, 89, 41, 3, 641, 5, 3, 11, 3, 29,
  191, 113, 2, 5, 41, 5, 3, 2, 11, 11, 89, 3, 53, 3, 281, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check5 : checkBlock 1459 block5 = true := by decide +kernel

private theorem covers5 {n : ℕ} (hl : 1459 ≤ n) (hu : n < 1523) :
    ∃ p, valid n p = true :=
  witness_of_block check5 hl (by exact hu)

private def block6 : List ℕ := [
  3, 2, 5, 29, 29, 2, 3, 23, 11, 29, 29, 191, 5, 11, 5, 2,
  83, 41, 179, 5, 83, 11, 3, 179, 5, 2, 41, 131, 11, 5, 23, 2,
  3, 2, 11, 3, 41, 53, 29, 5, 89, 3, 11, 11, 89, 2, 2, 5,
  2, 11, 53, 3, 5, 89, 5, 29, 2, 23, 2, 5, 3, 3, 113, 179]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check6 : checkBlock 1523 block6 = true := by decide +kernel

private theorem covers6 {n : ℕ} (hl : 1523 ≤ n) (hu : n < 1587) :
    ∃ p, valid n p = true :=
  witness_of_block check6 hl (by exact hu)

private def block7 : List ℕ := [
  11, 2, 11, 5, 11, 89, 2, 41, 23, 131, 131, 53, 2, 11, 11, 5,
  2, 23, 131, 29, 89, 2, 23, 5, 2, 131, 53, 11, 5, 179, 29, 89,
  23, 11, 2, 5, 5, 2, 5, 41, 5, 2, 41, 5, 131, 5, 53, 2,
  3, 29, 41, 2, 3, 11, 2, 5, 3, 3, 3, 2, 11, 5, 3, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check7 : checkBlock 1587 block7 = true := by decide +kernel

private theorem covers7 {n : ℕ} (hl : 1587 ≤ n) (hu : n < 1651) :
    ∃ p, valid n p = true :=
  witness_of_block check7 hl (by exact hu)

private def block8 : List ℕ := [
  131, 11, 2, 2, 11, 11, 11, 2, 3, 5, 11, 5, 53, 2, 113, 29,
  5, 2, 3, 41, 2, 11, 3, 3, 113, 2, 509, 5, 2, 5, 2, 29,
  3, 23, 3, 11, 5, 2, 53, 5, 179, 11, 5, 23, 11, 2, 11, 419,
  191, 3, 239, 89, 173, 53, 3, 131, 11, 23, 3, 5, 41, 41, 3, 113]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check8 : checkBlock 1651 block8 = true := by decide +kernel

private theorem covers8 {n : ℕ} (hl : 1651 ≤ n) (hu : n < 1715) :
    ∃ p, valid n p = true :=
  witness_of_block check8 hl (by exact hu)

private def block9 : List ℕ := [
  11, 179, 179, 3, 2, 233, 179, 29, 29, 2, 5, 11, 29, 53, 53, 3,
  41, 179, 3, 3, 11, 11, 29, 2, 131, 5, 2, 5, 3, 41, 5, 2,
  11, 53, 41, 3, 29, 89, 2, 131, 83, 29, 5, 83, 2, 11, 2, 41,
  83, 3, 5, 2, 29, 2, 2, 3, 41, 29, 23, 41, 11, 29, 11, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check9 : checkBlock 1715 block9 = true := by decide +kernel

private theorem covers9 {n : ℕ} (hl : 1715 ≤ n) (hu : n < 1779) :
    ∃ p, valid n p = true :=
  witness_of_block check9 hl (by exact hu)

private def block10 : List ℕ := [
  173, 3, 41, 131, 5, 23, 23, 11, 251, 3, 3, 173, 29, 131, 3, 23,
  3, 89, 191, 3, 53, 41, 11, 5, 3, 113, 83, 89, 41, 53, 53, 11,
  29, 5, 2, 11, 3, 191, 5, 5, 3, 53, 179, 29, 2, 3, 23, 2,
  11, 5, 3, 3, 2, 29, 5, 3, 11, 2, 11, 53, 11, 3, 11, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check10 : checkBlock 1779 block10 = true := by decide +kernel

private theorem covers10 {n : ℕ} (hl : 1779 ≤ n) (hu : n < 1843) :
    ∃ p, valid n p = true :=
  witness_of_block check10 hl (by exact hu)

private def block11 : List ℕ := [
  5, 2, 3, 239, 41, 3, 41, 11, 11, 179, 29, 191, 11, 89, 5, 29,
  2, 191, 11, 11, 5, 23, 41, 2, 29, 2, 3, 5, 11, 239, 83, 2,
  41, 29, 239, 2, 2, 5, 41, 5, 2, 113, 23, 29, 5, 2, 2, 23,
  179, 41, 2, 11, 3, 2, 11, 2, 83, 3, 2, 29, 3, 2, 5, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check11 : checkBlock 1843 block11 = true := by decide +kernel

private theorem covers11 {n : ℕ} (hl : 1843 ≤ n) (hu : n < 1907) :
    ∃ p, valid n p = true :=
  witness_of_block check11 hl (by exact hu)

private def block12 : List ℕ := [
  41, 5, 41, 23, 131, 131, 53, 2, 53, 89, 11, 83, 3, 3, 29, 5,
  3, 233, 5, 2, 41, 3, 3, 3, 179, 41, 3, 11, 83, 2, 41, 23,
  173, 41, 29, 5, 2, 23, 5, 2, 131, 2, 23, 23, 2, 11, 113, 3,
  53, 2, 89, 29, 53, 3, 29, 191, 2, 11, 3, 281, 11, 53, 53, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check12 : checkBlock 1907 block12 = true := by decide +kernel

private theorem covers12 {n : ℕ} (hl : 1907 ≤ n) (hu : n < 1971) :
    ∃ p, valid n p = true :=
  witness_of_block check12 hl (by exact hu)

private def block13 : List ℕ := [
  11, 29, 53, 2, 233, 191, 5, 5, 11, 11, 419, 41, 659, 2, 5, 11,
  41, 23, 23, 3, 29, 131, 2, 53, 11, 11, 11, 2, 131, 23, 29, 5,
  23, 2, 11, 179, 179, 509, 3, 11, 11, 11, 2, 2, 5, 29, 41, 2,
  41, 11, 89, 5, 3, 2, 83, 41, 11, 23, 2, 5, 179, 29, 5, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check13 : checkBlock 1971 block13 = true := by decide +kernel

private theorem covers13 {n : ℕ} (hl : 1971 ≤ n) (hu : n < 2035) :
    ∃ p, valid n p = true :=
  witness_of_block check13 hl (by exact hu)

private def block14 : List ℕ := [
  3, 2, 5, 89, 3, 53, 2, 11, 29, 2, 41, 131, 11, 3, 41, 3,
  179, 41, 53, 113, 23, 41, 5, 2, 11, 41, 2, 11, 2, 11, 5, 131,
  41, 3, 2, 11, 2, 5, 3, 2, 3, 41, 89, 2, 2, 5, 29, 5,
  53, 173, 3, 2, 11, 2, 2, 23, 2, 41, 2, 41, 5, 11, 5, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check14 : checkBlock 2035 block14 = true := by decide +kernel

private theorem covers14 {n : ℕ} (hl : 2035 ≤ n) (hu : n < 2099) :
    ∃ p, valid n p = true :=
  witness_of_block check14 hl (by exact hu)

private def block15 : List ℕ := [
  3, 3, 191, 251, 3, 2, 23, 41, 5, 89, 23, 131, 131, 41, 3, 2,
  3, 131, 5, 53, 41, 3, 41, 41, 89, 641, 173, 2, 41, 83, 53, 3,
  2, 131, 5, 2, 5, 41, 239, 29, 83, 5, 11, 29, 3, 3, 131, 11,
  5, 2, 23, 23, 2, 191, 3, 41, 11, 2, 89, 23, 53, 5, 179, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check15 : checkBlock 2099 block15 = true := by decide +kernel

private theorem covers15 {n : ℕ} (hl : 2099 ≤ n) (hu : n < 2163) :
    ∃ p, valid n p = true :=
  witness_of_block check15 hl (by exact hu)

private def block16 : List ℕ := [
  89, 3, 23, 2, 5, 3, 2, 41, 2, 5, 233, 11, 23, 89, 179, 173,
  41, 41, 191, 239, 2, 2, 3, 2, 41, 2, 3, 11, 11, 11, 2, 3,
  3, 29, 239, 89, 113, 53, 29, 5, 2, 41, 3, 2, 29, 2, 11, 173,
  11, 191, 23, 53, 3, 41, 29, 3, 3, 5, 191, 89, 2, 11, 5, 89]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check16 : checkBlock 2163 block16 = true := by decide +kernel

private theorem covers16 {n : ℕ} (hl : 2163 ≤ n) (hu : n < 2227) :
    ∃ p, valid n p = true :=
  witness_of_block check16 hl (by exact hu)

private def block17 : List ℕ := [
  89, 3, 2, 11, 11, 11, 5, 113, 3, 41, 89, 2, 11, 173, 29, 29,
  3, 2, 23, 11, 491, 53, 2, 5, 131, 5, 2, 11, 53, 2, 41, 5,
  281, 3, 29, 41, 2, 11, 5, 2, 131, 2, 41, 3, 2, 191, 3, 53,
  5, 29, 41, 2, 11, 3, 191, 11, 53, 2, 23, 131, 191, 179, 3, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check17 : checkBlock 2227 block17 = true := by decide +kernel

private theorem covers17 {n : ℕ} (hl : 2227 ≤ n) (hu : n < 2291) :
    ∃ p, valid n p = true :=
  witness_of_block check17 hl (by exact hu)

private def block18 : List ℕ := [
  359, 29, 3, 41, 173, 2, 41, 3, 191, 11, 2, 5, 2, 2, 53, 179,
  431, 2, 2, 3, 191, 29, 3, 23, 3, 191, 5, 5, 173, 53, 11, 29,
  2, 11, 3, 2, 41, 5, 3, 41, 41, 11, 89, 2, 11, 29, 131, 29,
  11, 53, 89, 131, 5, 3, 11, 191, 5, 29, 11, 5, 2, 11, 2, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check18 : checkBlock 2291 block18 = true := by decide +kernel

private theorem covers18 {n : ℕ} (hl : 2291 ≤ n) (hu : n < 2355) :
    ∃ p, valid n p = true :=
  witness_of_block check18 hl (by exact hu)

private def block19 : List ℕ := [
  5, 41, 5, 3, 2, 5, 89, 251, 5, 2, 11, 179, 131, 2, 2, 5,
  239, 41, 3, 53, 3, 29, 359, 2, 113, 3, 41, 11, 23, 11, 53, 359,
  5, 3, 3, 41, 2, 131, 2, 2, 83, 29, 29, 2, 2, 83, 41, 239,
  5, 251, 131, 11, 11, 23, 293, 3, 11, 11, 83, 23, 5, 131, 11, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check19 : checkBlock 2355 block19 = true := by decide +kernel

private theorem covers19 {n : ℕ} (hl : 2355 ≤ n) (hu : n < 2419) :
    ∃ p, valid n p = true :=
  witness_of_block check19 hl (by exact hu)

private def block20 : List ℕ := [
  11, 41, 131, 131, 23, 3, 23, 2, 5, 89, 3, 41, 179, 11, 653, 11,
  5, 131, 131, 23, 2, 5, 89, 359, 173, 2, 23, 11, 131, 2, 53, 23,
  179, 11, 2, 191, 5, 2, 41, 3, 293, 41, 2, 29, 179, 11, 3, 251,
  29, 173, 2, 5, 11, 5, 2, 23, 11, 89, 41, 2, 2, 3, 41, 191]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check20 : checkBlock 2419 block20 = true := by decide +kernel

private theorem covers20 {n : ℕ} (hl : 2419 ≤ n) (hu : n < 2483) :
    ∃ p, valid n p = true :=
  witness_of_block check20 hl (by exact hu)

private def block21 : List ℕ := [
  5, 3, 3, 89, 41, 89, 11, 3, 11, 191, 443, 3, 233, 2, 11, 113,
  233, 5, 11, 131, 2, 53, 5, 29, 5, 2, 2, 3, 131, 41, 23, 173,
  11, 2, 251, 23, 11, 3, 11, 179, 2, 3, 11, 89, 89, 2, 2, 83,
  41, 5, 3, 3, 53, 11, 11, 53, 2, 23, 2, 41, 419, 2, 3, 239]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check21 : checkBlock 2483 block21 = true := by decide +kernel

private theorem covers21 {n : ℕ} (hl : 2483 ≤ n) (hu : n < 2547) :
    ∃ p, valid n p = true :=
  witness_of_block check21 hl (by exact hu)

private def block22 : List ℕ := [
  131, 5, 11, 83, 89, 11, 3, 41, 5, 11, 5, 3, 293, 3, 2, 761,
  3, 2, 5, 251, 179, 3, 3, 131, 11, 5, 23, 23, 3, 191, 41, 2,
  23, 173, 11, 5, 23, 23, 5, 2, 41, 23, 2, 5, 2, 359, 53, 11,
  53, 41, 5, 2, 23, 23, 2, 5, 2, 23, 53, 29, 41, 3, 41, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check22 : checkBlock 2547 block22 = true := by decide +kernel

private theorem covers22 {n : ℕ} (hl : 2547 ≤ n) (hu : n < 2611) :
    ∃ p, valid n p = true :=
  witness_of_block check22 hl (by exact hu)

private def block23 : List ℕ := [
  29, 41, 53, 2, 5, 11, 29, 5, 2, 173, 131, 11, 3, 2, 3, 131,
  89, 2, 2, 41, 29, 41, 2, 11, 83, 89, 131, 89, 173, 3, 191, 5,
  23, 251, 11, 41, 29, 2, 11, 3, 29, 5, 2, 113, 41, 179, 1451, 2,
  3, 83, 29, 5, 3, 3, 113, 11, 11, 5, 3, 11, 2, 41, 2, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check23 : checkBlock 2611 block23 = true := by decide +kernel

private theorem covers23 {n : ℕ} (hl : 2611 ≤ n) (hu : n < 2675) :
    ∃ p, valid n p = true :=
  witness_of_block check23 hl (by exact hu)

private def block24 : List ℕ := [
  5, 29, 29, 233, 3, 431, 2, 5, 5, 113, 3, 2, 5, 29, 23, 113,
  41, 5, 2, 683, 281, 11, 89, 23, 3, 5, 29, 29, 2, 23, 23, 41,
  5, 5, 11, 11, 2, 5, 2, 53, 5, 2, 5, 179, 233, 5, 41, 251,
  29, 2, 41, 29, 5, 3, 113, 5, 89, 131, 83, 2, 23, 41, 191, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check24 : checkBlock 2675 block24 = true := by decide +kernel

private theorem covers24 {n : ℕ} (hl : 2675 ≤ n) (hu : n < 2739) :
    ∃ p, valid n p = true :=
  witness_of_block check24 hl (by exact hu)

private def block25 : List ℕ := [
  2, 3, 131, 11, 5, 2, 11, 2, 11, 53, 3, 5, 2, 29, 3, 2,
  41, 2, 29, 3, 11, 11, 89, 41, 2, 113, 41, 131, 131, 113, 2, 41,
  29, 5, 23, 3, 173, 2, 29, 83, 3, 3, 2, 5, 2, 2, 23, 29,
  89, 2, 11, 11, 131, 89, 2, 2, 53, 2, 41, 5, 3, 3, 41, 239]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check25 : checkBlock 2739 block25 = true := by decide +kernel

private theorem covers25 {n : ℕ} (hl : 2739 ≤ n) (hu : n < 2803) :
    ∃ p, valid n p = true :=
  witness_of_block check25 hl (by exact hu)

private def block26 : List ℕ := [
  89, 23, 5, 191, 11, 23, 3, 5, 2, 179, 3, 41, 3, 281, 41, 3,
  53, 3, 131, 179, 5, 11, 41, 11, 89, 23, 2, 3, 131, 179, 2, 41,
  3, 89, 5, 5, 23, 3, 41, 89, 3, 113, 83, 11, 41, 359, 251, 41,
  2, 131, 89, 23, 41, 2, 11, 53, 3, 23, 11, 29, 2, 2, 3, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check26 : checkBlock 2803 block26 = true := by decide +kernel

private theorem covers26 {n : ℕ} (hl : 2803 ≤ n) (hu : n < 2867) :
    ∃ p, valid n p = true :=
  witness_of_block check26 hl (by exact hu)

private def block27 : List ℕ := [
  251, 2, 3, 53, 131, 11, 5, 3, 11, 41, 5, 179, 2, 3, 2, 29,
  53, 3, 173, 131, 29, 2, 41, 83, 179, 431, 23, 11, 11, 11, 5, 29,
  41, 761, 239, 11, 2, 11, 3, 89, 191, 2, 3, 173, 11, 359, 2, 3,
  11, 2, 251, 2, 3, 11, 11, 29, 5, 53, 83, 2, 29, 53, 2, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check27 : checkBlock 2867 block27 = true := by decide +kernel

private theorem covers27 {n : ℕ} (hl : 2867 ≤ n) (hu : n < 2931) :
    ∃ p, valid n p = true :=
  witness_of_block check27 hl (by exact hu)

private def block28 : List ℕ := [
  89, 179, 5, 2, 3, 359, 131, 2, 2, 743, 2, 5, 3, 3, 83, 11,
  41, 3, 41, 41, 131, 89, 3, 83, 5, 131, 11, 3, 3, 11, 29, 29,
  3, 191, 53, 2, 41, 3, 83, 113, 29, 5, 2, 23, 3, 191, 179, 3,
  3, 23, 2, 5, 2, 11, 5, 2, 5, 3, 23, 23, 29, 29, 2, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check28 : checkBlock 2931 block28 = true := by decide +kernel

private theorem covers28 {n : ℕ} (hl : 2931 ≤ n) (hu : n < 2995) :
    ∃ p, valid n p = true :=
  witness_of_block check28 hl (by exact hu)

private def block29 : List ℕ := [
  233, 2, 11, 83, 2, 11, 359, 11, 5, 2, 131, 2, 41, 83, 2, 11,
  11, 29, 23, 443, 41, 2, 11, 3, 1013, 53, 11, 41, 5, 2, 3, 29,
  179, 3, 251, 3, 2, 5, 3, 23, 251, 41, 5, 23, 3, 23, 29, 41,
  3, 41, 53, 29, 5, 53, 2, 83, 131, 11, 5, 3, 53, 2, 131, 179]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check29 : checkBlock 2995 block29 = true := by decide +kernel

private theorem covers29 {n : ℕ} (hl : 2995 ≤ n) (hu : n < 3059) :
    ∃ p, valid n p = true :=
  witness_of_block check29 hl (by exact hu)

private def block30 : List ℕ := [
  3, 5, 2, 29, 3, 2, 5, 2, 281, 2, 11, 5, 2, 5, 5, 23,
  41, 29, 5, 5, 2, 3, 41, 11, 2, 2, 5, 11, 41, 5, 2, 3,
  89, 29, 29, 53, 3, 2, 491, 3, 3, 251, 29, 29, 3, 113, 41, 11,
  41, 5, 2, 11, 2, 11, 3, 3, 3, 41, 239, 2, 2, 23, 2, 89]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check30 : checkBlock 3059 block30 = true := by decide +kernel

private theorem covers30 {n : ℕ} (hl : 3059 ≤ n) (hu : n < 3123) :
    ∃ p, valid n p = true :=
  witness_of_block check30 hl (by exact hu)

private def block31 : List ℕ := [
  5, 41, 131, 131, 5, 2, 191, 53, 239, 11, 179, 2, 3, 41, 179, 53,
  3, 3, 29, 5, 3, 131, 3, 281, 11, 3, 83, 23, 89, 131, 113, 2,
  3, 179, 719, 2, 23, 11, 11, 89, 53, 11, 173, 41, 131, 83, 11, 83,
  2, 41, 23, 3, 11, 2, 5, 29, 83, 5, 2, 419, 29, 2, 5, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check31 : checkBlock 3123 block31 = true := by decide +kernel

private theorem covers31 {n : ℕ} (hl : 3123 ≤ n) (hu : n < 3187) :
    ∃ p, valid n p = true :=
  witness_of_block check31 hl (by exact hu)

private def block32 : List ℕ := [
  5, 5, 11, 3, 11, 5, 29, 11, 23, 179, 41, 23, 23, 11, 2, 29,
  53, 53, 5, 11, 41, 23, 3, 251, 2, 29, 3, 53, 11, 29, 131, 2,
  11, 53, 131, 131, 233, 83, 23, 29, 41, 3, 11, 173, 2, 41, 83, 3,
  3, 359, 5, 5, 11, 53, 2, 89, 3, 11, 11, 179, 131, 5, 191, 83]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check32 : checkBlock 3187 block32 = true := by decide +kernel

private theorem covers32 {n : ℕ} (hl : 3187 ≤ n) (hu : n < 3251) :
    ∃ p, valid n p = true :=
  witness_of_block check32 hl (by exact hu)

private def block33 : List ℕ := [
  41, 11, 23, 173, 3, 491, 5, 2, 53, 251, 251, 659, 5, 53, 41, 2,
  89, 3, 2, 191, 2, 29, 5, 2, 3, 2, 41, 5, 131, 23, 179, 89,
  113, 41, 3, 89, 5, 29, 2, 3, 11, 5, 5, 11, 191, 2, 5, 5,
  53, 53, 179, 41, 2, 11, 53, 11, 5, 2, 3, 5, 41, 5, 113, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check33 : checkBlock 3251 block33 = true := by decide +kernel

private theorem covers33 {n : ℕ} (hl : 3251 ≤ n) (hu : n < 3315) :
    ∃ p, valid n p = true :=
  witness_of_block check33 hl (by exact hu)

private def block34 : List ℕ := [
  5, 239, 29, 23, 2, 5, 11, 191, 3, 2, 113, 239, 89, 83, 11, 5,
  41, 5, 3, 11, 173, 41, 5, 83, 83, 11, 191, 41, 3, 131, 3, 11,
  89, 5, 131, 5, 131, 41, 2, 113, 11, 2, 431, 2, 11, 53, 239, 29,
  2, 3, 3, 29, 359, 2, 11, 41, 11, 5, 23, 3, 11, 11, 5, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check34 : checkBlock 3315 block34 = true := by decide +kernel

private theorem covers34 {n : ℕ} (hl : 3315 ≤ n) (hu : n < 3379) :
    ∃ p, valid n p = true :=
  witness_of_block check34 hl (by exact hu)

private def block35 : List ℕ := [
  3, 5, 11, 89, 2, 23, 3, 29, 11, 3, 2, 5, 2, 359, 2, 2,
  53, 11, 5, 29, 3, 191, 2, 29, 3, 2, 41, 191, 29, 29, 11, 3,
  251, 11, 2, 2, 3, 11, 29, 89, 131, 3, 29, 11, 5, 3, 3, 2,
  11, 2, 53, 5, 11, 5, 29, 2, 5, 29, 11, 2, 41, 131, 11, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check35 : checkBlock 3379 block35 = true := by decide +kernel

private theorem covers35 {n : ℕ} (hl : 3379 ≤ n) (hu : n < 3443) :
    ∃ p, valid n p = true :=
  witness_of_block check35 hl (by exact hu)

private def block36 : List ℕ := [
  2, 113, 23, 41, 11, 5, 3, 11, 89, 11, 29, 3, 5, 2, 11, 23,
  11, 11, 11, 41, 53, 2, 5, 2, 11, 233, 53, 3, 239, 131, 2, 191,
  5, 11, 11, 3, 2, 3, 11, 5, 23, 83, 23, 2, 41, 3, 3, 3,
  2, 29, 2, 23, 53, 2, 41, 179, 2, 53, 11, 89, 293, 191, 3, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check36 : checkBlock 3443 block36 = true := by decide +kernel

private theorem covers36 {n : ℕ} (hl : 3443 ≤ n) (hu : n < 3507) :
    ∃ p, valid n p = true :=
  witness_of_block check36 hl (by exact hu)

private def block37 : List ℕ := [
  29, 2, 2, 53, 11, 5, 5, 23, 131, 29, 5, 5, 3, 11, 131, 11,
  2, 11, 5, 2, 131, 3, 53, 41, 41, 131, 5, 2, 3, 239, 11, 53,
  41, 3, 89, 11, 3, 3, 5, 131, 191, 29, 53, 11, 2, 131, 3, 3,
  3, 29, 5, 2, 53, 23, 11, 191, 3, 293, 23, 2, 11, 3, 83, 53]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check37 : checkBlock 3507 block37 = true := by decide +kernel

private theorem covers37 {n : ℕ} (hl : 3507 ≤ n) (hu : n < 3571) :
    ∃ p, valid n p = true :=
  witness_of_block check37 hl (by exact hu)

private def block38 : List ℕ := [
  89, 11, 3, 3, 233, 2, 5, 5, 53, 5, 2, 11, 2, 23, 3, 29,
  29, 53, 23, 3, 11, 29, 29, 11, 5, 2, 89, 83, 3, 113, 41, 191,
  5, 53, 3, 29, 41, 23, 2, 23, 11, 5, 3, 41, 5, 41, 5, 29,
  3, 41, 2, 11, 2, 11, 3, 131, 5, 23, 41, 5, 2, 5, 3, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check38 : checkBlock 3571 block38 = true := by decide +kernel

private theorem covers38 {n : ℕ} (hl : 3571 ≤ n) (hu : n < 3635) :
    ∃ p, valid n p = true :=
  witness_of_block check38 hl (by exact hu)

private def block39 : List ℕ := [
  11, 29, 641, 3, 11, 41, 41, 29, 5, 2, 251, 11, 41, 3, 53, 11,
  41, 89, 2, 3, 5, 281, 359, 83, 2, 5, 11, 239, 5, 2, 3, 191,
  29, 3, 11, 3, 179, 89, 5, 83, 3, 191, 41, 29, 233, 41, 89, 11,
  2, 83, 3, 11, 5, 5, 53, 3, 29, 41, 2, 3, 1103, 29, 29, 509]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check39 : checkBlock 3635 block39 = true := by decide +kernel

private theorem covers39 {n : ℕ} (hl : 3635 ≤ n) (hu : n < 3699) :
    ∃ p, valid n p = true :=
  witness_of_block check39 hl (by exact hu)

private def block40 : List ℕ := [
  11, 3, 431, 251, 2, 11, 173, 2, 41, 2, 23, 23, 2, 41, 3, 11,
  53, 29, 251, 2, 11, 53, 11, 5, 53, 11, 3, 29, 29, 5, 2, 3,
  2, 131, 3, 2, 3, 11, 11, 2, 3, 5, 11, 179, 23, 23, 5, 2,
  5, 3, 3, 191, 179, 41, 2, 53, 3, 131, 5, 83, 2, 11, 2, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check40 : checkBlock 3699 block40 = true := by decide +kernel

private theorem covers40 {n : ℕ} (hl : 3699 ≤ n) (hu : n < 3763) :
    ∃ p, valid n p = true :=
  witness_of_block check40 hl (by exact hu)

private def block41 : List ℕ := [
  2, 11, 3, 41, 29, 5, 2, 41, 11, 29, 5, 83, 3, 2, 41, 83,
  53, 53, 29, 131, 83, 3, 293, 41, 5, 23, 41, 3, 89, 41, 3, 3,
  11, 179, 89, 53, 2, 11, 359, 89, 2, 3, 5, 11, 29, 3, 53, 3,
  29, 5, 2, 11, 3, 11, 5, 89, 191, 23, 41, 431, 3, 113, 53, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check41 : checkBlock 3763 block41 = true := by decide +kernel

private theorem covers41 {n : ℕ} (hl : 3763 ≤ n) (hu : n < 3827) :
    ∃ p, valid n p = true :=
  witness_of_block check41 hl (by exact hu)

private def block42 : List ℕ := [
  89, 3, 2, 233, 11, 5, 179, 3, 5, 41, 11, 2, 293, 3, 11, 239,
  3, 23, 173, 29, 41, 359, 3, 83, 11, 11, 3, 131, 5, 11, 179, 89,
  2, 23, 2, 29, 3, 41, 53, 89, 131, 2, 41, 5, 89, 41, 2, 23,
  431, 251, 5, 2, 23, 11, 11, 251, 3, 113, 5, 2, 239, 2, 11, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check42 : checkBlock 3827 block42 = true := by decide +kernel

private theorem covers42 {n : ℕ} (hl : 3827 ≤ n) (hu : n < 3891) :
    ∃ p, valid n p = true :=
  witness_of_block check42 hl (by exact hu)

private def block43 : List ℕ := [
  2, 131, 3, 3, 3, 11, 5, 3, 2, 53, 11, 41, 2, 2, 3, 2,
  89, 53, 3, 3, 2, 89, 23, 11, 191, 41, 131, 3, 2, 5, 41, 29,
  3, 23, 41, 179, 131, 2, 2, 3, 131, 11, 2, 83, 5, 191, 131, 23,
  251, 3, 11, 131, 23, 3, 3, 29, 89, 5, 11, 41, 29, 5, 29, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check43 : checkBlock 3891 block43 = true := by decide +kernel

private theorem covers43 {n : ℕ} (hl : 3891 ≤ n) (hu : n < 3955) :
    ∃ p, valid n p = true :=
  witness_of_block check43 hl (by exact hu)

private def block44 : List ℕ := [
  281, 2, 11, 89, 3, 5, 29, 89, 3, 41, 23, 41, 5, 53, 11, 3,
  11, 239, 2, 2, 11, 239, 11, 23, 2, 11, 89, 239, 3, 11, 11, 29,
  11, 3, 3, 41, 41, 29, 3, 191, 131, 89, 29, 113, 3, 3, 131, 5,
  3, 41, 11, 41, 131, 2, 53, 11, 11, 191, 23, 11, 3, 2, 41, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check44 : checkBlock 3955 block44 = true := by decide +kernel

private theorem covers44 {n : ℕ} (hl : 3955 ≤ n) (hu : n < 4019) :
    ∃ p, valid n p = true :=
  witness_of_block check44 hl (by exact hu)

private def block45 : List ℕ := [
  11, 41, 41, 5, 23, 3, 41, 359, 5, 23, 3, 23, 179, 131, 2, 53,
  11, 11, 41, 3, 11, 5, 2, 11, 293, 53, 3, 281, 41, 3, 41, 3,
  2, 41, 23, 131, 53, 41, 41, 2, 2, 23, 29, 89, 3, 41, 233, 11,
  29, 3, 41, 11, 11, 131, 173, 3, 3, 41, 41, 5, 113, 5, 179, 251]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check45 : checkBlock 4019 block45 = true := by decide +kernel

private theorem covers45 {n : ℕ} (hl : 4019 ≤ n) (hu : n < 4083) :
    ∃ p, valid n p = true :=
  witness_of_block check45 hl (by exact hu)

private def block46 : List ℕ := [
  3, 11, 53, 89, 131, 2, 2, 5, 2, 89, 2, 113, 5, 41, 191, 2,
  2, 173, 251, 5, 113, 2, 3, 2, 29, 83, 3, 11, 131, 11, 293, 2,
  41, 2, 29, 3, 3, 11, 491, 5, 5, 41, 5, 11, 131, 2, 131, 41,
  29, 5, 23, 41, 3, 2, 89, 3, 11, 3, 41, 251, 5, 113, 5, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check46 : checkBlock 4083 block46 = true := by decide +kernel

private theorem covers46 {n : ℕ} (hl : 4083 ≤ n) (hu : n < 4147) :
    ∃ p, valid n p = true :=
  witness_of_block check46 hl (by exact hu)

private def block47 : List ℕ := [
  5, 5, 2, 41, 29, 5, 2, 11, 5, 11, 29, 53, 3, 5, 239, 11,
  2, 3, 83, 191, 11, 29, 23, 11, 239, 11, 113, 23, 173, 2, 11, 3,
  293, 5, 29, 131, 53, 3, 11, 431, 179, 53, 2, 53, 11, 719, 89, 2,
  5, 11, 5, 89, 131, 5, 11, 41, 173, 131, 113, 11, 5, 29, 11, 491]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check47 : checkBlock 4147 block47 = true := by decide +kernel

private theorem covers47 {n : ℕ} (hl : 4147 ≤ n) (hu : n < 4211) :
    ∃ p, valid n p = true :=
  witness_of_block check47 hl (by exact hu)

private def block48 : List ℕ := [
  2, 5, 2, 3, 5, 89, 89, 2, 233, 41, 29, 11, 83, 11, 23, 11,
  239, 2, 11, 5, 11, 191, 29, 23, 53, 239, 11, 5, 191, 5, 179, 11,
  5, 41, 5, 131, 5, 3, 3, 3, 2, 239, 83, 11, 3, 89, 11, 29,
  3, 41, 191, 29, 29, 23, 3, 11, 5, 3, 11, 3, 2, 5, 53, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check48 : checkBlock 4211 block48 = true := by decide +kernel

private theorem covers48 {n : ℕ} (hl : 4211 ≤ n) (hu : n < 4275) :
    ∃ p, valid n p = true :=
  witness_of_block check48 hl (by exact hu)

private def block49 : List ℕ := [
  3, 2, 131, 2, 3, 5, 89, 29, 1049, 23, 113, 131, 29, 3, 2, 53,
  29, 29, 2, 41, 83, 41, 11, 113, 11, 3, 29, 179, 23, 23, 53, 2,
  5, 3, 41, 3, 29, 5, 5, 2, 11, 41, 11, 2, 53, 11, 11, 29,
  293, 11, 11, 29, 41, 3, 2, 3, 29, 5, 83, 83, 53, 2, 89, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check49 : checkBlock 4275 block49 = true := by decide +kernel

private theorem covers49 {n : ℕ} (hl : 4275 ≤ n) (hu : n < 4339) :
    ∃ p, valid n p = true :=
  witness_of_block check49 hl (by exact hu)

private def block50 : List ℕ := [
  23, 431, 2, 251, 2, 41, 5, 41, 5, 2, 23, 3, 11, 131, 5, 2,
  41, 179, 5, 23, 11, 53, 2, 11, 53, 23, 3, 29, 29, 23, 83, 3,
  191, 131, 5, 11, 11, 2, 5, 23, 3, 41, 2, 131, 53, 11, 23, 179,
  41, 2, 3, 5, 11, 29, 2, 2, 5, 2, 5, 23, 3, 53, 41, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check50 : checkBlock 4339 block50 = true := by decide +kernel

private theorem covers50 {n : ℕ} (hl : 4339 ≤ n) (hu : n < 4403) :
    ∃ p, valid n p = true :=
  witness_of_block check50 hl (by exact hu)

private def block51 : List ℕ := [
  173, 11, 23, 191, 191, 5, 2, 5, 41, 29, 29, 83, 3, 11, 191, 83,
  3, 53, 419, 29, 113, 2, 5, 41, 29, 2, 11, 173, 179, 359, 53, 191,
  83, 41, 5, 3, 2, 3, 2, 41, 5, 3, 11, 179, 41, 2, 53, 5,
  11, 29, 3, 53, 191, 11, 41, 3, 53, 131, 11, 5, 3, 11, 173, 191]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check51 : checkBlock 4403 block51 = true := by decide +kernel

private theorem covers51 {n : ℕ} (hl : 4403 ≤ n) (hu : n < 4467) :
    ∃ p, valid n p = true :=
  witness_of_block check51 hl (by exact hu)

private def block52 : List ℕ := [
  5, 113, 23, 23, 2, 179, 3, 11, 23, 29, 11, 3, 491, 5, 11, 89,
  2, 41, 5, 179, 89, 2, 2, 11, 89, 5, 29, 53, 3, 29, 89, 5,
  2, 11, 2, 11, 5, 11, 5, 2, 191, 83, 2, 11, 2, 5, 2, 11,
  11, 239, 89, 179, 41, 41, 29, 5, 179, 2, 3, 131, 41, 2, 3, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check52 : checkBlock 4467 block52 = true := by decide +kernel

private theorem covers52 {n : ℕ} (hl : 4467 ≤ n) (hu : n < 4531) :
    ∃ p, valid n p = true :=
  witness_of_block check52 hl (by exact hu)

private def block53 : List ℕ := [
  29, 29, 3, 11, 131, 89, 5, 3, 3, 41, 179, 89, 3, 3, 41, 131,
  359, 53, 3, 23, 29, 5, 5, 83, 3, 29, 41, 83, 3, 53, 2, 11,
  2, 2, 113, 11, 5, 3, 11, 5, 41, 5, 29, 53, 3, 131, 5, 2,
  113, 3, 29, 191, 2, 251, 5, 29, 29, 443, 131, 5, 2, 11, 29, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check53 : checkBlock 4531 block53 = true := by decide +kernel

private theorem covers53 {n : ℕ} (hl : 4531 ≤ n) (hu : n < 4595) :
    ∃ p, valid n p = true :=
  witness_of_block check53 hl (by exact hu)

private def block54 : List ℕ := [
  3, 179, 29, 5, 53, 53, 41, 131, 2, 83, 41, 29, 281, 2, 11, 11,
  11, 131, 5, 113, 41, 11, 5, 53, 23, 3, 2, 191, 29, 2, 3, 29,
  491, 5, 53, 41, 2, 11, 23, 2, 3, 2, 41, 359, 2, 41, 2, 41,
  3, 23, 5, 11, 29, 2, 83, 5, 29, 1409, 3, 113, 53, 2, 89, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check54 : checkBlock 4595 block54 = true := by decide +kernel

private theorem covers54 {n : ℕ} (hl : 4595 ≤ n) (hu : n < 4659) :
    ∃ p, valid n p = true :=
  witness_of_block check54 hl (by exact hu)

private def block55 : List ℕ := [
  83, 3, 29, 41, 2, 11, 5, 41, 251, 5, 2, 41, 2, 11, 23, 11,
  5, 11, 11, 3, 2, 5, 11, 29, 5, 53, 3, 191, 5, 2, 11, 3,
  29, 251, 83, 2, 3, 131, 5, 29, 113, 113, 11, 5, 3, 2, 233, 41,
  5, 83, 131, 83, 11, 131, 2, 2, 83, 29, 5, 2, 2, 281, 11, 131]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check55 : checkBlock 4659 block55 = true := by decide +kernel

private theorem covers55 {n : ℕ} (hl : 4659 ≤ n) (hu : n < 4723) :
    ∃ p, valid n p = true :=
  witness_of_block check55 hl (by exact hu)

private def block56 : List ℕ := [
  5, 3, 191, 89, 191, 53, 83, 3, 2, 131, 3, 3, 131, 131, 5, 2,
  2, 53, 89, 5, 3, 2, 41, 11, 131, 2, 23, 5, 11, 41, 359, 3,
  5, 179, 41, 233, 3, 53, 2, 131, 23, 11, 41, 2, 5, 23, 41, 3,
  41, 5, 3, 2, 173, 29, 29, 2, 41, 3, 29, 131, 2, 281, 3, 41]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check56 : checkBlock 4723 block56 = true := by decide +kernel

private theorem covers56 {n : ℕ} (hl : 4723 ≤ n) (hu : n < 4787) :
    ∃ p, valid n p = true :=
  witness_of_block check56 hl (by exact hu)

private def block57 : List ℕ := [
  41, 3, 83, 3, 11, 11, 3, 131, 5, 11, 41, 3, 2, 5, 2, 11,
  29, 3, 5, 41, 239, 23, 41, 23, 29, 89, 53, 131, 23, 2, 29, 5,
  23, 3, 29, 251, 5, 53, 11, 2, 131, 5, 11, 3, 11, 41, 3, 2,
  11, 2, 41, 29, 23, 5, 251, 41, 3, 3, 3, 179, 29, 173, 2, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check57 : checkBlock 4787 block57 = true := by decide +kernel

private theorem covers57 {n : ℕ} (hl : 4787 ≤ n) (hu : n < 4851) :
    ∃ p, valid n p = true :=
  witness_of_block check57 hl (by exact hu)

private def block58 : List ℕ := [
  239, 239, 5, 23, 3, 89, 239, 2, 11, 3, 29, 5, 2, 3, 23, 11,
  131, 53, 11, 3, 41, 11, 2, 23, 5, 419, 89, 23, 173, 3, 2, 179,
  5, 3, 5, 2, 11, 23, 3, 5, 89, 29, 239, 2, 5, 191, 5, 53,
  3, 11, 41, 41, 2, 2, 5, 131, 719, 3, 41, 5, 11, 131, 23, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check58 : checkBlock 4851 block58 = true := by decide +kernel

private theorem covers58 {n : ℕ} (hl : 4851 ≤ n) (hu : n < 4915) :
    ∃ p, valid n p = true :=
  witness_of_block check58 hl (by exact hu)

private def block59 : List ℕ := [
  3, 41, 179, 3, 53, 3, 11, 5, 2, 23, 41, 29, 5, 29, 11, 53,
  2, 11, 179, 113, 41, 11, 5, 2, 2, 131, 2, 29, 5, 83, 3, 89,
  5, 2, 2, 3, 2, 41, 2, 83, 113, 131, 11, 5, 191, 5, 11, 5,
  29, 3, 11, 131, 41, 3, 11, 23, 29, 29, 3, 11, 23, 11, 5, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check59 : checkBlock 4915 block59 = true := by decide +kernel

private theorem covers59 {n : ℕ} (hl : 4915 ≤ n) (hu : n < 4979) :
    ∃ p, valid n p = true :=
  witness_of_block check59 hl (by exact hu)

private def block60 : List ℕ := [
  2, 5, 89, 41, 3, 11, 23, 2, 5, 5, 3, 3, 2, 239, 3, 2,
  5, 2, 5, 53, 3, 3, 11, 11, 3, 2, 233, 29, 11, 2, 2, 53,
  41, 5, 2, 3, 53, 251, 89, 179, 11, 3, 89, 11, 5, 3, 5, 2,
  239, 83, 2, 3, 131, 29, 5, 23, 23, 179, 11, 2, 131, 41, 29, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check60 : checkBlock 4979 block60 = true := by decide +kernel

private theorem covers60 {n : ℕ} (hl : 4979 ≤ n) (hu : n < 5043) :
    ∃ p, valid n p = true :=
  witness_of_block check60 hl (by exact hu)

private def block61 : List ℕ := [
  2, 2, 5, 131, 5, 29, 3, 23, 11, 89, 5, 3, 83, 191, 41, 53,
  2, 23, 131, 5, 23, 2, 233, 2, 89, 3, 3, 5, 29, 5, 23, 11,
  53, 2, 179, 29, 53, 83, 2, 251, 53, 2, 41, 41, 11, 3, 11, 3,
  29, 41, 53, 173, 53, 251, 41, 5, 83, 53, 251, 11, 113, 11, 23, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check61 : checkBlock 5043 block61 = true := by decide +kernel

private theorem covers61 {n : ℕ} (hl : 5043 ≤ n) (hu : n < 5107) :
    ∃ p, valid n p = true :=
  witness_of_block check61 hl (by exact hu)

private def block62 : List ℕ := [
  5, 29, 2, 41, 41, 5, 29, 131, 173, 431, 89, 23, 11, 41, 2, 5,
  23, 2, 41, 29, 5, 179, 2, 53, 89, 11, 3, 233, 23, 2, 191, 113,
  2, 11, 29, 5, 2, 11, 293, 239, 359, 2, 11, 5, 89, 11, 173, 3,
  491, 41, 5, 5, 3, 23, 239, 41, 2, 2, 5, 131, 11, 3, 11, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check62 : checkBlock 5107 block62 = true := by decide +kernel

private theorem covers62 {n : ℕ} (hl : 5107 ≤ n) (hu : n < 5171) :
    ∃ p, valid n p = true :=
  witness_of_block check62 hl (by exact hu)

private def block63 : List ℕ := [
  11, 41, 3, 131, 83, 2, 89, 5, 23, 3, 2, 5, 5, 23, 83, 11,
  41, 3, 2, 11, 359, 5, 2, 23, 113, 179, 89, 359, 191, 5, 11, 29,
  23, 3, 3, 29, 11, 2, 2, 3, 281, 89, 2, 2, 3, 2, 41, 3,
  23, 5, 41, 29, 23, 23, 11, 131, 239, 5, 191, 41, 11, 509, 5, 113]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check63 : checkBlock 5171 block63 = true := by decide +kernel

private theorem covers63 {n : ℕ} (hl : 5171 ≤ n) (hu : n < 5235) :
    ∃ p, valid n p = true :=
  witness_of_block check63 hl (by exact hu)

private def block64 : List ℕ := [
  23, 191, 251, 53, 83, 3, 11, 41, 5, 3, 11, 2, 359, 23, 3, 41,
  11, 131, 2, 2, 11, 11, 359, 23, 2, 3, 2, 11, 29, 3, 5, 2,
  89, 5, 3, 3, 89, 41, 29, 23, 11, 2, 11, 5, 2, 5, 2, 5,
  3, 23, 3, 131, 179, 5, 41, 3, 2, 89, 5, 23, 3, 131, 41, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check64 : checkBlock 5235 block64 = true := by decide +kernel

private theorem covers64 {n : ℕ} (hl : 5235 ≤ n) (hu : n < 5299) :
    ∃ p, valid n p = true :=
  witness_of_block check64 hl (by exact hu)

private def block65 : List ℕ := [
  41, 53, 11, 131, 419, 233, 5, 89, 11, 2, 3, 23, 29, 131, 173, 53,
  5, 41, 5, 2, 41, 5, 2, 251, 113, 11, 3, 89, 5, 2, 41, 83,
  11, 719, 239, 2, 233, 29, 281, 2, 11, 11, 191, 251, 5, 11, 191, 2,
  5, 3, 173, 5, 2, 5, 23, 23, 3, 41, 11, 29, 53, 23, 29, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check65 : checkBlock 5299 block65 = true := by decide +kernel

private theorem covers65 {n : ℕ} (hl : 5299 ≤ n) (hu : n < 5363) :
    ∃ p, valid n p = true :=
  witness_of_block check65 hl (by exact hu)

private def block66 : List ℕ := [
  359, 2, 11, 179, 41, 2, 23, 3, 11, 131, 2, 83, 3, 191, 11, 5,
  173, 41, 359, 5, 2, 41, 5, 2, 89, 509, 23, 11, 2, 29, 2, 23,
  5, 2, 29, 23, 2, 23, 431, 41, 2, 53, 23, 131, 11, 2, 3, 3,
  41, 29, 29, 11, 173, 41, 89, 3, 2, 11, 2, 11, 2, 2, 293, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check66 : checkBlock 5363 block66 = true := by decide +kernel

private theorem covers66 {n : ℕ} (hl : 5363 ≤ n) (hu : n < 5427) :
    ∃ p, valid n p = true :=
  witness_of_block check66 hl (by exact hu)

private def block67 : List ℕ := [
  89, 2, 41, 23, 131, 5, 173, 2, 11, 131, 5, 5, 3, 53, 41, 251,
  233, 3, 3, 2, 5, 2, 2, 5, 41, 5, 53, 251, 41, 89, 89, 2,
  23, 23, 29, 11, 5, 53, 173, 11, 5, 5, 2, 3, 251, 11, 179, 3,
  41, 11, 11, 3, 3, 5, 2, 41, 5, 2, 593, 2, 239, 29, 83, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check67 : checkBlock 5427 block67 = true := by decide +kernel

private theorem covers67 {n : ℕ} (hl : 5427 ≤ n) (hu : n < 5491) :
    ∃ p, valid n p = true :=
  witness_of_block check67 hl (by exact hu)

private def block68 : List ℕ := [
  359, 11, 2, 3, 53, 11, 41, 3, 23, 3, 41, 359, 83, 83, 23, 2,
  251, 3, 191, 83, 11, 251, 2, 2, 5, 179, 5, 2, 3, 41, 179, 239,
  3, 3, 5, 11, 131, 509, 2, 23, 131, 239, 113, 11, 53, 41, 11, 2,
  2, 53, 11, 5, 83, 41, 11, 11, 29, 293, 2, 41, 359, 29, 173, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check68 : checkBlock 5491 block68 = true := by decide +kernel

private theorem covers68 {n : ℕ} (hl : 5491 ≤ n) (hu : n < 5555) :
    ∃ p, valid n p = true :=
  witness_of_block check68 hl (by exact hu)

private def block69 : List ℕ := [
  5, 11, 131, 83, 2, 173, 29, 41, 23, 53, 5, 2, 5, 3, 3, 23,
  11, 41, 113, 3, 3, 191, 5, 2, 3, 23, 179, 11, 179, 41, 5, 2,
  89, 3, 11, 41, 281, 11, 83, 11, 3, 89, 5, 53, 11, 3, 2, 41,
  2, 23, 5, 41, 131, 5, 131, 5, 89, 41, 29, 41, 3, 179, 89, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check69 : checkBlock 5555 block69 = true := by decide +kernel

private theorem covers69 {n : ℕ} (hl : 5555 ≤ n) (hu : n < 5619) :
    ∃ p, valid n p = true :=
  witness_of_block check69 hl (by exact hu)

private def block70 : List ℕ := [
  2, 443, 911, 11, 2, 2, 11, 131, 29, 3, 2, 23, 41, 41, 23, 11,
  11, 2, 5, 53, 3, 131, 29, 5, 3, 2, 11, 359, 281, 23, 3, 5,
  29, 5, 3, 173, 5, 11, 29, 53, 23, 3, 2, 5, 53, 41, 3, 2,
  41, 83, 2, 11, 41, 89, 3, 2, 293, 2, 29, 3, 23, 3, 251, 179]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check70 : checkBlock 5619 block70 = true := by decide +kernel

private theorem covers70 {n : ℕ} (hl : 5619 ≤ n) (hu : n < 5683) :
    ∃ p, valid n p = true :=
  witness_of_block check70 hl (by exact hu)

private def block71 : List ℕ := [
  2, 11, 11, 11, 29, 2, 173, 3, 29, 5, 29, 83, 5, 11, 11, 29,
  3, 3, 2, 419, 2, 11, 53, 41, 131, 5, 2, 11, 89, 5, 3, 83,
  3, 11, 5, 29, 2, 41, 419, 11, 5, 11, 3, 11, 11, 3, 2, 23,
  131, 41, 23, 41, 443, 11, 131, 3, 131, 23, 2, 41, 83, 3, 3, 131]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check71 : checkBlock 5683 block71 = true := by decide +kernel

private theorem covers71 {n : ℕ} (hl : 5683 ≤ n) (hu : n < 5747) :
    ∃ p, valid n p = true :=
  witness_of_block check71 hl (by exact hu)

private def block72 : List ℕ := [
  659, 83, 11, 3, 11, 29, 23, 173, 83, 11, 179, 2, 53, 23, 2, 41,
  89, 53, 191, 29, 11, 293, 23, 5, 131, 131, 29, 41, 5, 179, 11, 53,
  11, 5, 2, 131, 23, 2, 233, 11, 29, 83, 41, 173, 251, 29, 83, 2,
  5, 29, 29, 5, 2, 83, 2, 359, 53, 23, 11, 2, 5, 3, 3, 41]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check72 : checkBlock 5747 block72 = true := by decide +kernel

private theorem covers72 {n : ℕ} (hl : 5747 ≤ n) (hu : n < 5811) :
    ∃ p, valid n p = true :=
  witness_of_block check72 hl (by exact hu)

private def block73 : List ℕ := [
  41, 11, 3, 2, 23, 11, 11, 83, 113, 5, 251, 239, 89, 53, 41, 2,
  239, 5, 3, 3, 191, 5, 23, 3, 5, 11, 191, 2, 11, 5, 2, 89,
  23, 3, 5, 11, 179, 5, 23, 23, 191, 41, 53, 11, 3, 179, 11, 3,
  53, 11, 2, 11, 23, 23, 53, 11, 131, 83, 3, 11, 251, 5, 53, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check73 : checkBlock 5811 block73 = true := by decide +kernel

private theorem covers73 {n : ℕ} (hl : 5811 ≤ n) (hu : n < 5875) :
    ∃ p, valid n p = true :=
  witness_of_block check73 hl (by exact hu)

private def block74 : List ℕ := [
  11, 2, 41, 3, 11, 3, 131, 131, 3, 2, 23, 29, 5, 23, 53, 53,
  11, 179, 3, 83, 41, 2, 11, 3, 83, 113, 2, 41, 2, 53, 41, 2,
  5, 2, 2, 5, 41, 5, 5, 3, 23, 2, 5, 23, 41, 83, 29, 5,
  3, 131, 3, 131, 491, 53, 3, 233, 11, 5, 3, 2, 11, 11, 131, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check74 : checkBlock 5875 block74 = true := by decide +kernel

private theorem covers74 {n : ℕ} (hl : 5875 ≤ n) (hu : n < 5939) :
    ∃ p, valid n p = true :=
  witness_of_block check74 hl (by exact hu)

private def block75 : List ℕ := [
  23, 11, 281, 11, 53, 2, 41, 179, 89, 2, 11, 3, 251, 191, 29, 131,
  5, 2, 11, 29, 3, 113, 89, 89, 2, 293, 3, 29, 191, 2, 191, 11,
  29, 131, 23, 2, 41, 29, 5, 23, 3, 41, 11, 5, 179, 3, 5, 2,
  179, 5, 23, 113, 2, 29, 23, 11, 3, 2, 131, 5, 2, 5, 2, 191]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check75 : checkBlock 5939 block75 = true := by decide +kernel

private theorem covers75 {n : ℕ} (hl : 5939 ≤ n) (hu : n < 6003) :
    ∃ p, valid n p = true :=
  witness_of_block check75 hl (by exact hu)

private def block76 : List ℕ := [
  3, 3, 3, 41, 29, 2, 2, 3, 89, 491, 2, 3, 41, 29, 5, 23,
  2, 23, 191, 89, 5, 53, 53, 11, 131, 3, 3, 3, 2, 131, 2, 3,
  53, 89, 11, 23, 3, 173, 11, 11, 2, 3, 41, 2, 11, 2, 2, 53,
  29, 179, 3, 3, 3, 179, 29, 5, 11, 5, 2, 5, 53, 2, 5, 89]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check76 : checkBlock 6003 block76 = true := by decide +kernel

private theorem covers76 {n : ℕ} (hl : 6003 ≤ n) (hu : n < 6067) :
    ∃ p, valid n p = true :=
  witness_of_block check76 hl (by exact hu)

private def block77 : List ℕ := [
  5, 3, 53, 11, 2, 29, 2, 11, 11, 11, 29, 2, 3, 41, 89, 131,
  29, 23, 3, 89, 179, 23, 233, 131, 11, 11, 2, 83, 23, 11, 5, 2,
  173, 5, 419, 29, 29, 113, 11, 131, 5, 2, 233, 5, 131, 29, 2, 23,
  173, 179, 29, 2, 23, 3, 191, 41, 83, 11, 3, 131, 29, 23, 2, 41]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check77 : checkBlock 6067 block77 = true := by decide +kernel

private theorem covers77 {n : ℕ} (hl : 6067 ≤ n) (hu : n < 6131) :
    ∃ p, valid n p = true :=
  witness_of_block check77 hl (by exact hu)

private def block78 : List ℕ := [
  41, 5, 3, 83, 11, 41, 5, 3, 2, 11, 89, 41, 83, 113, 11, 251,
  5, 2, 113, 3, 2, 41, 83, 23, 3, 11, 11, 2, 3, 23, 11, 131,
  23, 41, 83, 29, 29, 2, 2, 41, 179, 179, 2, 233, 83, 11, 5, 2,
  2, 3, 2, 5, 53, 3, 5, 239, 89, 83, 41, 3, 239, 11, 23, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check78 : checkBlock 6131 block78 = true := by decide +kernel

private theorem covers78 {n : ℕ} (hl : 6131 ≤ n) (hu : n < 6195) :
    ∃ p, valid n p = true :=
  witness_of_block check78 hl (by exact hu)

private def block79 : List ℕ := [
  3, 2, 11, 29, 2, 3, 41, 5, 2, 11, 5, 11, 11, 29, 2, 5,
  89, 179, 23, 41, 41, 89, 5, 2, 11, 53, 41, 5, 23, 3, 3, 2,
  359, 2, 53, 5, 2, 131, 53, 1013, 5, 89, 29, 3, 131, 41, 509, 41,
  2, 2, 5, 2, 239, 5, 53, 251, 29, 251, 23, 2, 5, 89, 419, 239]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check79 : checkBlock 6195 block79 = true := by decide +kernel

private theorem covers79 {n : ℕ} (hl : 6195 ≤ n) (hu : n < 6259) :
    ∃ p, valid n p = true :=
  witness_of_block check79 hl (by exact hu)

private def block80 : List ℕ := [
  23, 83, 29, 431, 113, 53, 11, 41, 41, 5, 11, 5, 11, 131, 83, 2,
  53, 191, 29, 3, 53, 11, 41, 431, 2, 3, 3, 2, 5, 5, 11, 23,
  179, 131, 3, 53, 431, 2, 5, 29, 3, 41, 179, 5, 3, 431, 23, 29,
  5, 2, 3, 23, 2, 89, 2, 11, 3, 2, 41, 2, 2, 251, 191, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check80 : checkBlock 6259 block80 = true := by decide +kernel

private theorem covers80 {n : ℕ} (hl : 6259 ≤ n) (hu : n < 6323) :
    ∃ p, valid n p = true :=
  witness_of_block check80 hl (by exact hu)

private def block81 : List ℕ := [
  3, 53, 3, 29, 11, 3, 3, 593, 179, 5, 5, 11, 173, 29, 11, 23,
  11, 3, 89, 239, 2, 113, 83, 41, 179, 2, 11, 41, 11, 239, 53, 11,
  41, 2, 191, 5, 11, 11, 29, 5, 2, 11, 53, 2, 5, 5, 23, 431,
  281, 5, 2, 3, 5, 11, 41, 83, 2, 3, 41, 89, 2, 2, 5, 41]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check81 : checkBlock 6323 block81 = true := by decide +kernel

private theorem covers81 {n : ℕ} (hl : 6323 ≤ n) (hu : n < 6387) :
    ∃ p, valid n p = true :=
  witness_of_block check81 hl (by exact hu)

private def block82 : List ℕ := [
  239, 5, 2, 191, 191, 29, 83, 173, 3, 239, 11, 29, 23, 11, 179, 41,
  5, 3, 11, 29, 5, 173, 2, 3, 2, 11, 5, 11, 53, 509, 11, 5,
  3, 23, 641, 41, 2, 3, 11, 29, 239, 2, 23, 5, 29, 5, 53, 233,
  53, 131, 89, 2, 2, 5, 2, 29, 5, 3, 53, 131, 29, 5, 2, 83]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check82 : checkBlock 6387 block82 = true := by decide +kernel

private theorem covers82 {n : ℕ} (hl : 6387 ≤ n) (hu : n < 6451) :
    ∃ p, valid n p = true :=
  witness_of_block check82 hl (by exact hu)

private def block83 : List ℕ := [
  11, 251, 29, 41, 5, 2, 5, 3, 23, 131, 2, 11, 3, 2, 233, 131,
  431, 5, 3, 3, 761, 5, 173, 53, 3, 11, 239, 3, 53, 3, 431, 11,
  2, 11, 3, 2, 5, 53, 131, 131, 29, 5, 3, 2, 5, 191, 11, 5,
  3, 53, 29, 1031, 23, 3, 5, 659, 5, 29, 113, 11, 131, 89, 173, 131]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check83 : checkBlock 6451 block83 = true := by decide +kernel

private theorem covers83 {n : ℕ} (hl : 6451 ≤ n) (hu : n < 6515) :
    ∃ p, valid n p = true :=
  witness_of_block check83 hl (by exact hu)

private def block84 : List ℕ := [
  3, 11, 41, 3, 11, 5, 89, 251, 53, 113, 11, 131, 5, 5, 2, 3,
  11, 11, 2, 2, 53, 281, 29, 53, 2, 3, 29, 5, 5, 233, 641, 2,
  41, 89, 3, 5, 2, 5, 5, 2, 53, 2, 239, 29, 23, 53, 41, 5,
  23, 3, 23, 2, 5, 5, 2, 5, 29, 41, 83, 11, 5, 29, 131, 83]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check84 : checkBlock 6515 block84 = true := by decide +kernel

private theorem covers84 {n : ℕ} (hl : 6515 ≤ n) (hu : n < 6579) :
    ∃ p, valid n p = true :=
  witness_of_block check84 hl (by exact hu)

private def block85 : List ℕ := [
  23, 3, 11, 29, 3, 11, 5, 11, 11, 29, 41, 3, 2, 5, 5, 11,
  83, 251, 11, 173, 11, 53, 131, 5, 23, 53, 41, 41, 5, 419, 131, 113,
  239, 41, 2, 11, 23, 89, 131, 5, 11, 53, 11, 29, 29, 2, 3, 131,
  5, 2, 131, 23, 191, 41, 23, 2, 5, 251, 5, 2, 83, 191, 41, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check85 : checkBlock 6579 block85 = true := by decide +kernel

private theorem covers85 {n : ℕ} (hl : 6579 ≤ n) (hu : n < 6643) :
    ∃ p, valid n p = true :=
  witness_of_block check85 hl (by exact hu)

private def block86 : List ℕ := [
  2, 2, 5, 41, 131, 5, 11, 83, 41, 5, 53, 83, 11, 2, 5, 53,
  23, 41, 131, 41, 3, 83, 11, 179, 29, 23, 2, 23, 29, 5, 2, 233,
  251, 2, 239, 5, 3, 3, 2, 41, 83, 3, 11, 11, 5, 3, 2, 3,
  41, 239, 23, 41, 23, 2, 11, 2, 3, 3, 29, 5, 5, 11, 5, 281]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check86 : checkBlock 6643 block86 = true := by decide +kernel

private theorem covers86 {n : ℕ} (hl : 6643 ≤ n) (hu : n < 6707) :
    ∃ p, valid n p = true :=
  witness_of_block check86 hl (by exact hu)

private def block87 : List ℕ := [
  131, 233, 41, 11, 2, 89, 3, 23, 3, 2, 89, 3, 2, 3, 251, 89,
  53, 23, 3, 89, 11, 5, 83, 11, 11, 29, 3, 2, 3, 431, 179, 83,
  3, 173, 179, 5, 3, 11, 131, 2, 191, 23, 53, 113, 41, 419, 29, 2,
  5, 11, 359, 3, 2, 5, 2, 641, 5, 3, 83, 89, 41, 2, 3, 53]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check87 : checkBlock 6707 block87 = true := by decide +kernel

private theorem covers87 {n : ℕ} (hl : 6707 ≤ n) (hu : n < 6771) :
    ∃ p, valid n p = true :=
  witness_of_block check87 hl (by exact hu)

private def block88 : List ℕ := [
  29, 29, 53, 2, 3, 2, 5, 5, 113, 191, 11, 191, 23, 23, 23, 179,
  5, 29, 2, 11, 11, 41, 3, 431, 53, 11, 191, 23, 113, 23, 251, 191,
  23, 3, 3, 41, 5, 23, 11, 53, 2, 41, 53, 53, 5, 29, 29, 53,
  23, 191, 11, 191, 29, 3, 83, 2, 89, 53, 2, 5, 2, 29, 5, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check88 : checkBlock 6771 block88 = true := by decide +kernel

private theorem covers88 {n : ℕ} (hl : 6771 ≤ n) (hu : n < 6835) :
    ∃ p, valid n p = true :=
  witness_of_block check88 hl (by exact hu)

private def block89 : List ℕ := [
  53, 131, 29, 2, 191, 11, 2, 179, 23, 2, 3, 11, 29, 53, 3, 11,
  131, 89, 89, 131, 3, 29, 191, 3, 11, 5, 29, 5, 2, 251, 5, 29,
  5, 53, 3, 3, 251, 5, 53, 23, 5, 281, 5, 2, 2, 5, 11, 11,
  53, 11, 251, 11, 11, 23, 11, 23, 191, 5, 53, 2, 131, 191, 11, 113]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check89 : checkBlock 6835 block89 = true := by decide +kernel

private theorem covers89 {n : ℕ} (hl : 6835 ≤ n) (hu : n < 6899) :
    ∃ p, valid n p = true :=
  witness_of_block check89 hl (by exact hu)

private def block90 : List ℕ := [
  53, 3, 191, 29, 83, 2, 3, 359, 11, 5, 3, 5, 2, 179, 83, 113,
  113, 2, 5, 5, 83, 3, 11, 11, 3, 2, 5, 11, 5, 2, 173, 23,
  29, 41, 89, 11, 131, 2, 5, 3, 83, 3, 2, 191, 239, 2, 5, 11,
  1481, 233, 3, 5, 2, 11, 509, 53, 23, 41, 11, 5, 23, 5, 11, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check90 : checkBlock 6899 block90 = true := by decide +kernel

private theorem covers90 {n : ℕ} (hl : 6899 ≤ n) (hu : n < 6963) :
    ∃ p, valid n p = true :=
  witness_of_block check90 hl (by exact hu)

private def block91 : List ℕ := [
  2, 431, 23, 131, 251, 53, 3, 131, 2, 419, 83, 23, 113, 41, 179, 3,
  3, 3, 359, 41, 2, 431, 11, 239, 29, 5, 11, 3, 11, 179, 2, 131,
  3, 41, 11, 2, 83, 53, 2, 11, 3, 3, 191, 2, 131, 3, 2, 23,
  2, 5, 29, 2, 3, 131, 5, 2, 2, 23, 2, 41, 23, 491, 131, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check91 : checkBlock 6963 block91 = true := by decide +kernel

private theorem covers91 {n : ℕ} (hl : 6963 ≤ n) (hu : n < 7027) :
    ∃ p, valid n p = true :=
  witness_of_block check91 hl (by exact hu)

private def block92 : List ℕ := [
  5, 53, 113, 3, 41, 179, 113, 11, 41, 131, 29, 23, 23, 3, 89, 11,
  5, 2, 3, 41, 5, 5, 23, 3, 29, 11, 2, 41, 3, 281, 29, 233,
  23, 653, 2, 179, 239, 3, 131, 41, 5, 53, 113, 3, 11, 179, 2, 3,
  113, 29, 5, 53, 2, 41, 11, 179, 23, 2, 83, 11, 11, 23, 3, 83]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check92 : checkBlock 7027 block92 = true := by decide +kernel

private theorem covers92 {n : ℕ} (hl : 7027 ≤ n) (hu : n < 7091) :
    ∃ p, valid n p = true :=
  witness_of_block check92 hl (by exact hu)

private def block93 : List ℕ := [
  2, 89, 113, 2, 11, 2, 29, 2, 2, 53, 2, 41, 233, 11, 3, 2,
  5, 173, 83, 3, 2, 5, 83, 2, 3, 11, 41, 5, 11, 11, 179, 131,
  53, 41, 23, 29, 41, 5, 11, 173, 281, 29, 2, 83, 41, 2, 131, 23,
  3, 131, 11, 29, 3, 3, 3, 2, 5, 2, 11, 53, 89, 5, 593, 53]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check93 : checkBlock 7091 block93 = true := by decide +kernel

private theorem covers93 {n : ℕ} (hl : 7091 ≤ n) (hu : n < 7155) :
    ∃ p, valid n p = true :=
  witness_of_block check93 hl (by exact hu)

private def block94 : List ℕ := [
  23, 29, 179, 83, 3, 11, 359, 131, 83, 3, 41, 2, 131, 23, 11, 5,
  11, 5, 5, 23, 11, 131, 89, 5, 2, 11, 761, 11, 5, 11, 23, 11,
  179, 2, 191, 11, 2, 41, 3, 233, 53, 29, 41, 3, 23, 53, 131, 239,
  5, 2, 5, 2, 89, 2, 3, 3, 239, 11, 5, 2, 5, 359, 89, 53]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check94 : checkBlock 7155 block94 = true := by decide +kernel

private theorem covers94 {n : ℕ} (hl : 7155 ≤ n) (hu : n < 7219) :
    ∃ p, valid n p = true :=
  witness_of_block check94 hl (by exact hu)

private def block95 : List ℕ := [
  23, 5, 131, 11, 83, 41, 23, 179, 11, 443, 11, 3, 179, 5, 29, 2,
  251, 41, 89, 53, 2, 23, 179, 509, 2, 2, 281, 29, 11, 2, 2, 5,
  191, 41, 2, 2, 3, 251, 41, 83, 53, 3, 11, 29, 3, 3, 113, 29,
  5, 3, 113, 431, 359, 251, 2, 11, 5, 2, 719, 29, 3, 41, 2, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check95 : checkBlock 7219 block95 = true := by decide +kernel

private theorem covers95 {n : ℕ} (hl : 7219 ≤ n) (hu : n < 7283) :
    ∃ p, valid n p = true :=
  witness_of_block check95 hl (by exact hu)

private def block96 : List ℕ := [
  113, 2, 11, 11, 491, 53, 2, 83, 2, 191, 5, 11, 3, 131, 41, 23,
  131, 3, 131, 5, 29, 2, 11, 239, 5, 3, 11, 83, 11, 11, 29, 53,
  5, 29, 191, 2, 2, 53, 239, 131, 3, 53, 11, 41, 29, 5, 113, 23,
  2, 5, 5, 11, 11, 41, 5, 2, 3, 5, 29, 29, 113, 23, 293, 41]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check96 : checkBlock 7283 block96 = true := by decide +kernel

private theorem covers96 {n : ℕ} (hl : 7283 ≤ n) (hu : n < 7347) :
    ∃ p, valid n p = true :=
  witness_of_block check96 hl (by exact hu)

private def block97 : List ℕ := [
  419, 2, 3, 83, 11, 11, 3, 3, 3, 191, 29, 2, 2, 3, 191, 41,
  29, 3, 5, 29, 11, 53, 443, 11, 131, 239, 3, 2, 83, 11, 11, 23,
  41, 3, 11, 131, 3, 431, 3, 11, 11, 2, 53, 41, 29, 29, 233, 23,
  83, 2, 239, 83, 11, 5, 131, 29, 53, 41, 3, 41, 11, 2, 233, 131]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check97 : checkBlock 7347 block97 = true := by decide +kernel

private theorem covers97 {n : ℕ} (hl : 7347 ≤ n) (hu : n < 7411) :
    ∃ p, valid n p = true :=
  witness_of_block check97 hl (by exact hu)

private def block98 : List ℕ := [
  89, 5, 2, 2, 11, 29, 41, 233, 23, 83, 281, 29, 23, 593, 5, 2,
  29, 29, 3, 113, 251, 509, 23, 131, 131, 239, 11, 5, 41, 23, 11, 29,
  23, 2, 3, 29, 179, 3, 41, 3, 89, 191, 3, 3, 3, 29, 191, 2,
  53, 23, 29, 41, 53, 2, 11, 11, 179, 23, 2, 3, 2, 179, 53, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check98 : checkBlock 7411 block98 = true := by decide +kernel

private theorem covers98 {n : ℕ} (hl : 7411 ≤ n) (hu : n < 7475) :
    ∃ p, valid n p = true :=
  witness_of_block check98 hl (by exact hu)

private def block99 : List ℕ := [
  113, 2, 5, 5, 3, 3, 11, 89, 89, 191, 11, 191, 131, 5, 3, 3,
  179, 131, 29, 41, 3, 29, 179, 3, 2, 41, 179, 11, 89, 53, 23, 179,
  41, 179, 3, 41, 89, 29, 179, 53, 11, 2, 11, 5, 293, 113, 11, 131,
  3, 113, 23, 2, 281, 23, 41, 11, 89, 11, 3, 41, 11, 2, 5, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check99 : checkBlock 7475 block99 = true := by decide +kernel

private theorem covers99 {n : ℕ} (hl : 7475 ≤ n) (hu : n < 7539) :
    ∃ p, valid n p = true :=
  witness_of_block check99 hl (by exact hu)

private def block100 : List ℕ := [
  11, 5, 2, 5, 23, 2, 83, 11, 11, 3, 41, 3, 41, 11, 2, 2,
  3, 11, 89, 173, 191, 5, 29, 41, 3, 23, 23, 2, 89, 173, 23, 5,
  11, 29, 113, 113, 41, 719, 419, 3, 2, 3, 41, 5, 3, 131, 173, 29,
  29, 2, 3, 53, 2, 41, 5, 2, 41, 11, 11, 89, 2, 41, 89, 29]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check100 : checkBlock 7539 block100 = true := by decide +kernel

private theorem covers100 {n : ℕ} (hl : 7539 ≤ n) (hu : n < 7603) :
    ∃ p, valid n p = true :=
  witness_of_block check100 hl (by exact hu)

private def block101 : List ℕ := [
  2, 11, 53, 2, 29, 2, 3, 23, 11, 179, 2, 2, 3, 179, 179, 53,
  3, 83, 41, 5, 3, 2, 5, 89, 41, 5, 2, 23, 2, 5, 2, 191,
  3, 11, 29, 23, 53, 11, 179, 5, 3, 173, 5, 641, 41, 53, 83, 3,
  11, 11, 23, 23, 23, 2, 131, 2, 3, 41, 2, 5, 29, 2, 5, 89]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check101 : checkBlock 7603 block101 = true := by decide +kernel

private theorem covers101 {n : ℕ} (hl : 7603 ≤ n) (hu : n < 7667) :
    ∃ p, valid n p = true :=
  witness_of_block check101 hl (by exact hu)

private def block102 : List ℕ := [
  131, 173, 11, 83, 29, 11, 233, 2, 5, 89, 239, 53, 53, 11, 41, 41,
  5, 281, 11, 2, 11, 3, 53, 23, 11, 11, 29, 3, 251, 191, 41, 2,
  11, 3, 29, 11, 3, 3, 11, 29, 239, 3, 83, 11, 11, 191, 23, 11,
  11, 29, 5, 179, 23, 3, 11, 131, 3, 113, 5, 29, 5, 3, 281, 83]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check102 : checkBlock 7667 block102 = true := by decide +kernel

private theorem covers102 {n : ℕ} (hl : 7667 ≤ n) (hu : n < 7731) :
    ∃ p, valid n p = true :=
  witness_of_block check102 hl (by exact hu)

private def block103 : List ℕ := [
  131, 5, 2, 11, 53, 2, 191, 23, 2, 3, 2, 11, 173, 3, 5, 41,
  29, 5, 23, 41, 11, 5, 3, 53, 11, 2, 239, 83, 2, 3, 131, 89,
  2, 41, 53, 11, 41, 5, 2, 5, 281, 29, 89, 53, 5, 2, 179, 3,
  53, 53, 2, 41, 5, 23, 3, 2, 5, 53, 41, 41, 2, 5, 2, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check103 : checkBlock 7731 block103 = true := by decide +kernel

private theorem covers103 {n : ℕ} (hl : 7731 ≤ n) (hu : n < 7795) :
    ∃ p, valid n p = true :=
  witness_of_block check103 hl (by exact hu)

private def block104 : List ℕ := [
  11, 29, 5, 5, 53, 53, 29, 89, 83, 3, 83, 179, 359, 113, 11, 11,
  29, 89, 2, 41, 11, 11, 11, 3, 23, 5, 2, 11, 23, 2, 11, 41,
  29, 2, 2, 3, 89, 41, 2, 11, 3, 179, 5, 2, 2, 191, 2, 131,
  53, 11, 3, 11, 5, 3, 173, 3, 41, 41, 23, 3, 293, 2, 131, 23]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check104 : checkBlock 7795 block104 = true := by decide +kernel

private theorem covers104 {n : ℕ} (hl : 7795 ≤ n) (hu : n < 7859) :
    ∃ p, valid n p = true :=
  witness_of_block check104 hl (by exact hu)

private def block105 : List ℕ := [
  2, 233, 29, 131, 173, 2, 5, 11, 659, 5, 11, 131, 2, 11, 2, 251,
  23, 29, 29, 2, 3, 3, 89, 5, 5, 41, 5, 11, 11, 29, 3, 191,
  281, 5, 2, 83, 11, 11, 29, 89, 2, 41, 251, 239, 2, 41, 3, 41,
  89, 23, 3, 3, 2, 5, 3, 23, 173, 659, 5, 3, 11, 5, 41, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check105 : checkBlock 7859 block105 = true := by decide +kernel

private theorem covers105 {n : ℕ} (hl : 7859 ≤ n) (hu : n < 7923) :
    ∃ p, valid n p = true :=
  witness_of_block check105 hl (by exact hu)

private def block106 : List ℕ := [
  2, 3, 41, 11, 419, 5, 2, 233, 89, 11, 83, 3, 3, 29, 5, 3,
  3, 5, 179, 11, 23, 53, 11, 2, 11, 233, 2, 5, 191, 41, 23, 3,
  11, 431, 11, 2, 41, 5, 89, 41, 2, 3, 113, 11, 191, 23, 2, 5,
  11, 41, 2, 23, 11, 29, 89, 2, 53, 23, 11, 5, 29, 41, 53, 131]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check106 : checkBlock 7923 block106 = true := by decide +kernel

private theorem covers106 {n : ℕ} (hl : 7923 ≤ n) (hu : n < 7987) :
    ∃ p, valid n p = true :=
  witness_of_block check106 hl (by exact hu)

private def block107 : List ℕ := [
  239, 3, 23, 5, 2, 11, 83, 23, 53, 29, 131, 5, 3, 3, 2, 11,
  2, 11, 11, 131, 89, 5, 83, 3, 11, 11, 5, 2, 41, 2, 29, 5,
  23, 3, 191, 5, 3, 2, 3, 251, 131, 3, 3, 5, 11, 239, 53, 41,
  3, 11, 5, 239, 11, 443, 89, 11, 2, 3, 41, 41, 5, 3, 233, 53]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check107 : checkBlock 7987 block107 = true := by decide +kernel

private theorem covers107 {n : ℕ} (hl : 7987 ≤ n) (hu : n < 8051) :
    ∃ p, valid n p = true :=
  witness_of_block check107 hl (by exact hu)

private def block108 : List ℕ := [
  41, 179, 29, 83, 41, 2, 191, 3, 2, 53, 89, 29, 89, 11, 443, 2,
  29, 2, 41, 53, 29, 11, 53, 191, 131, 179, 11, 23, 2, 233, 41, 131,
  3, 41, 53, 251, 11, 3, 11, 5, 179, 29, 2, 3, 41, 179, 5, 29,
  23, 3, 11, 11, 443, 83, 3, 239, 89, 173, 53, 23, 2, 191, 2, 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check108 : checkBlock 8051 block108 = true := by decide +kernel

private theorem covers108 {n : ℕ} (hl : 8051 ≤ n) (hu : n < 8115) :
    ∃ p, valid n p = true :=
  witness_of_block check108 hl (by exact hu)

private def block109 : List ℕ := [
  23, 2, 131, 3, 11, 5, 2, 11, 2, 11, 41, 2, 11, 2, 11, 3,
  2, 191, 29, 23, 3, 41, 431, 5, 113, 5, 89, 29, 5, 3, 3, 239,
  239, 5, 2, 3, 179, 5, 2, 41, 23, 179, 29, 2, 11, 5, 239, 29,
  23, 23, 11, 2, 239, 29, 3, 3, 41, 89, 3, 11, 131, 11, 5, 5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check109 : checkBlock 8115 block109 = true := by decide +kernel

private theorem covers109 {n : ℕ} (hl : 8115 ≤ n) (hu : n < 8179) :
    ∃ p, valid n p = true :=
  witness_of_block check109 hl (by exact hu)

private def block110 : List ℕ := [
  53, 23, 41, 5, 2, 23, 3, 89, 179, 2, 191, 173, 2, 11]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem check110 : checkBlock 8179 block110 = true := by decide +kernel

private theorem covers110 {n : ℕ} (hl : 8179 ≤ n) (hu : n < 8193) :
    ∃ p, valid n p = true :=
  witness_of_block check110 hl (by exact hu)

private theorem finite {n : ℕ} (hl : 1138 < n) (hu : n ≤ 8192) :
    ∃ p, valid n p = true := by
  by_cases h55 : n < 4659
  · by_cases h27 : n < 2867
    · by_cases h13 : n < 1971
      · by_cases h6 : n < 1523
        · by_cases h3 : n < 1331
          · by_cases h1 : n < 1203
            · exact covers0 (by omega) (by omega)
            · by_cases h2 : n < 1267
              · exact covers1 (by omega) (by omega)
              · exact covers2 (by omega) (by omega)
          · by_cases h4 : n < 1395
            · exact covers3 (by omega) (by omega)
            · by_cases h5 : n < 1459
              · exact covers4 (by omega) (by omega)
              · exact covers5 (by omega) (by omega)
        · by_cases h9 : n < 1715
          · by_cases h7 : n < 1587
            · exact covers6 (by omega) (by omega)
            · by_cases h8 : n < 1651
              · exact covers7 (by omega) (by omega)
              · exact covers8 (by omega) (by omega)
          · by_cases h11 : n < 1843
            · by_cases h10 : n < 1779
              · exact covers9 (by omega) (by omega)
              · exact covers10 (by omega) (by omega)
            · by_cases h12 : n < 1907
              · exact covers11 (by omega) (by omega)
              · exact covers12 (by omega) (by omega)
      · by_cases h20 : n < 2419
        · by_cases h16 : n < 2163
          · by_cases h14 : n < 2035
            · exact covers13 (by omega) (by omega)
            · by_cases h15 : n < 2099
              · exact covers14 (by omega) (by omega)
              · exact covers15 (by omega) (by omega)
          · by_cases h18 : n < 2291
            · by_cases h17 : n < 2227
              · exact covers16 (by omega) (by omega)
              · exact covers17 (by omega) (by omega)
            · by_cases h19 : n < 2355
              · exact covers18 (by omega) (by omega)
              · exact covers19 (by omega) (by omega)
        · by_cases h23 : n < 2611
          · by_cases h21 : n < 2483
            · exact covers20 (by omega) (by omega)
            · by_cases h22 : n < 2547
              · exact covers21 (by omega) (by omega)
              · exact covers22 (by omega) (by omega)
          · by_cases h25 : n < 2739
            · by_cases h24 : n < 2675
              · exact covers23 (by omega) (by omega)
              · exact covers24 (by omega) (by omega)
            · by_cases h26 : n < 2803
              · exact covers25 (by omega) (by omega)
              · exact covers26 (by omega) (by omega)
    · by_cases h41 : n < 3763
      · by_cases h34 : n < 3315
        · by_cases h30 : n < 3059
          · by_cases h28 : n < 2931
            · exact covers27 (by omega) (by omega)
            · by_cases h29 : n < 2995
              · exact covers28 (by omega) (by omega)
              · exact covers29 (by omega) (by omega)
          · by_cases h32 : n < 3187
            · by_cases h31 : n < 3123
              · exact covers30 (by omega) (by omega)
              · exact covers31 (by omega) (by omega)
            · by_cases h33 : n < 3251
              · exact covers32 (by omega) (by omega)
              · exact covers33 (by omega) (by omega)
        · by_cases h37 : n < 3507
          · by_cases h35 : n < 3379
            · exact covers34 (by omega) (by omega)
            · by_cases h36 : n < 3443
              · exact covers35 (by omega) (by omega)
              · exact covers36 (by omega) (by omega)
          · by_cases h39 : n < 3635
            · by_cases h38 : n < 3571
              · exact covers37 (by omega) (by omega)
              · exact covers38 (by omega) (by omega)
            · by_cases h40 : n < 3699
              · exact covers39 (by omega) (by omega)
              · exact covers40 (by omega) (by omega)
      · by_cases h48 : n < 4211
        · by_cases h44 : n < 3955
          · by_cases h42 : n < 3827
            · exact covers41 (by omega) (by omega)
            · by_cases h43 : n < 3891
              · exact covers42 (by omega) (by omega)
              · exact covers43 (by omega) (by omega)
          · by_cases h46 : n < 4083
            · by_cases h45 : n < 4019
              · exact covers44 (by omega) (by omega)
              · exact covers45 (by omega) (by omega)
            · by_cases h47 : n < 4147
              · exact covers46 (by omega) (by omega)
              · exact covers47 (by omega) (by omega)
        · by_cases h51 : n < 4403
          · by_cases h49 : n < 4275
            · exact covers48 (by omega) (by omega)
            · by_cases h50 : n < 4339
              · exact covers49 (by omega) (by omega)
              · exact covers50 (by omega) (by omega)
          · by_cases h53 : n < 4531
            · by_cases h52 : n < 4467
              · exact covers51 (by omega) (by omega)
              · exact covers52 (by omega) (by omega)
            · by_cases h54 : n < 4595
              · exact covers53 (by omega) (by omega)
              · exact covers54 (by omega) (by omega)
  · by_cases h83 : n < 6451
    · by_cases h69 : n < 5555
      · by_cases h62 : n < 5107
        · by_cases h58 : n < 4851
          · by_cases h56 : n < 4723
            · exact covers55 (by omega) (by omega)
            · by_cases h57 : n < 4787
              · exact covers56 (by omega) (by omega)
              · exact covers57 (by omega) (by omega)
          · by_cases h60 : n < 4979
            · by_cases h59 : n < 4915
              · exact covers58 (by omega) (by omega)
              · exact covers59 (by omega) (by omega)
            · by_cases h61 : n < 5043
              · exact covers60 (by omega) (by omega)
              · exact covers61 (by omega) (by omega)
        · by_cases h65 : n < 5299
          · by_cases h63 : n < 5171
            · exact covers62 (by omega) (by omega)
            · by_cases h64 : n < 5235
              · exact covers63 (by omega) (by omega)
              · exact covers64 (by omega) (by omega)
          · by_cases h67 : n < 5427
            · by_cases h66 : n < 5363
              · exact covers65 (by omega) (by omega)
              · exact covers66 (by omega) (by omega)
            · by_cases h68 : n < 5491
              · exact covers67 (by omega) (by omega)
              · exact covers68 (by omega) (by omega)
      · by_cases h76 : n < 6003
        · by_cases h72 : n < 5747
          · by_cases h70 : n < 5619
            · exact covers69 (by omega) (by omega)
            · by_cases h71 : n < 5683
              · exact covers70 (by omega) (by omega)
              · exact covers71 (by omega) (by omega)
          · by_cases h74 : n < 5875
            · by_cases h73 : n < 5811
              · exact covers72 (by omega) (by omega)
              · exact covers73 (by omega) (by omega)
            · by_cases h75 : n < 5939
              · exact covers74 (by omega) (by omega)
              · exact covers75 (by omega) (by omega)
        · by_cases h79 : n < 6195
          · by_cases h77 : n < 6067
            · exact covers76 (by omega) (by omega)
            · by_cases h78 : n < 6131
              · exact covers77 (by omega) (by omega)
              · exact covers78 (by omega) (by omega)
          · by_cases h81 : n < 6323
            · by_cases h80 : n < 6259
              · exact covers79 (by omega) (by omega)
              · exact covers80 (by omega) (by omega)
            · by_cases h82 : n < 6387
              · exact covers81 (by omega) (by omega)
              · exact covers82 (by omega) (by omega)
    · by_cases h97 : n < 7347
      · by_cases h90 : n < 6899
        · by_cases h86 : n < 6643
          · by_cases h84 : n < 6515
            · exact covers83 (by omega) (by omega)
            · by_cases h85 : n < 6579
              · exact covers84 (by omega) (by omega)
              · exact covers85 (by omega) (by omega)
          · by_cases h88 : n < 6771
            · by_cases h87 : n < 6707
              · exact covers86 (by omega) (by omega)
              · exact covers87 (by omega) (by omega)
            · by_cases h89 : n < 6835
              · exact covers88 (by omega) (by omega)
              · exact covers89 (by omega) (by omega)
        · by_cases h93 : n < 7091
          · by_cases h91 : n < 6963
            · exact covers90 (by omega) (by omega)
            · by_cases h92 : n < 7027
              · exact covers91 (by omega) (by omega)
              · exact covers92 (by omega) (by omega)
          · by_cases h95 : n < 7219
            · by_cases h94 : n < 7155
              · exact covers93 (by omega) (by omega)
              · exact covers94 (by omega) (by omega)
            · by_cases h96 : n < 7283
              · exact covers95 (by omega) (by omega)
              · exact covers96 (by omega) (by omega)
      · by_cases h104 : n < 7795
        · by_cases h100 : n < 7539
          · by_cases h98 : n < 7411
            · exact covers97 (by omega) (by omega)
            · by_cases h99 : n < 7475
              · exact covers98 (by omega) (by omega)
              · exact covers99 (by omega) (by omega)
          · by_cases h102 : n < 7667
            · by_cases h101 : n < 7603
              · exact covers100 (by omega) (by omega)
              · exact covers101 (by omega) (by omega)
            · by_cases h103 : n < 7731
              · exact covers102 (by omega) (by omega)
              · exact covers103 (by omega) (by omega)
        · by_cases h107 : n < 7987
          · by_cases h105 : n < 7859
            · exact covers104 (by omega) (by omega)
            · by_cases h106 : n < 7923
              · exact covers105 (by omega) (by omega)
              · exact covers106 (by omega) (by omega)
          · by_cases h109 : n < 8115
            · by_cases h108 : n < 8051
              · exact covers107 (by omega) (by omega)
              · exact covers108 (by omega) (by omega)
            · by_cases h110 : n < 8179
              · exact covers109 (by omega) (by omega)
              · exact covers110 (by omega) (by omega)

/-- Even inputs beyond the certified range where the first two choices fail. -/
def H1 : Prop := ∀ n : ℕ, 8192 < n → n % 2 = 0 →
  ¬ (1 + (2 * n - 2) ^ 2).Prime → ¬ (4 + (2 * n - 3) ^ 2).Prime →
  ∃ p q : ℕ, 5 ≤ p ∧ 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime

/-- Odd inputs beyond the certified range where the first two choices fail. -/
def H2 : Prop := ∀ n : ℕ, 8192 < n → n % 2 = 1 →
  ¬ (1 + (2 * n - 2) ^ 2).Prime → ¬ (4 + (2 * n - 3) ^ 2).Prime →
  ∃ p q : ℕ, 5 ≤ p ∧ 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220554_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hb : n ≤ 8192
  · obtain ⟨p, hp⟩ := finite hn hb
    obtain ⟨q, hq⟩ := valid_sound hp
    exact ⟨p, q, hq⟩
  · have hlarge : 8192 < n := Nat.lt_of_not_ge hb
    by_cases htwo : (1 + (2 * n - 2) ^ 2).Prime
    · exact ⟨2, 2 * n - 2, by omega, by omega, by decide, by decide, htwo⟩
    · by_cases hthree : (4 + (2 * n - 3) ^ 2).Prime
      · exact ⟨3, 2 * n - 3, by omega, by omega, by decide, by decide, hthree⟩
      · obtain ⟨p, q, _, hq⟩ : ∃ p q : ℕ, 5 ≤ p ∧ 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧
            (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
          by_cases he : n % 2 = 0
          · exact h₁ n hlarge he htwo hthree
          · exact h₂ n hlarge (by omega) htwo hthree
        exact ⟨p, q, hq⟩

end OMA.R_oeis_a220554_R1_H2_R1_H2_R1
