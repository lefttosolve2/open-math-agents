import OMAReductions.R_oeis_a179481_R1
namespace Dec02A179481
open OMA.S_oeis_a179481
open Function

private def firstReturn (g : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => if k = 0 then g x == 1
    else g x != 1 && firstReturn g k (g x)

private theorem return_sound (g : ℕ → ℕ) (k x : ℕ) (h : firstReturn g k x = true) :
    0 < k ∧ g^[k] x = 1 ∧ ∀ j, 0 < j → j < k → g^[j] x ≠ 1 := by
  induction k generalizing x with
  | zero => simp [firstReturn] at h
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      have hx : g x = 1 := by simpa [firstReturn] using h
      refine ⟨by omega, ?_, ?_⟩
      · simpa using hx
      · intro j hj hj'; omega
    · have hp : g x ≠ 1 ∧ firstReturn g k (g x) = true := by
        simpa [firstReturn, hk, Bool.and_eq_true] using h
      obtain ⟨_, he, hmin⟩ := ih (g x) hp.2
      refine ⟨by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact he
      · intro j hj hj'
        cases j with
        | zero => omega
        | succ j =>
          rw [Function.iterate_succ_apply]
          by_cases h0 : j = 0
          · subst j; simpa using hp.1
          · exact hmin j (Nat.pos_of_ne_zero h0) (by omega)

private theorem per_eq (n p : ℕ) (h : firstReturn (f n) p 1 = true) : per n = p := by
  obtain ⟨hp, he, hmin⟩ := return_sound (f n) p 1 h
  let S : Set ℕ := {k : ℕ | 0 < k ∧ (f n)^[k] 1 = 1}
  have hm : p ∈ S := ⟨hp, he⟩
  have hle : sInf S ≤ p := Nat.sInf_le hm
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨p, hm⟩
  change 0 < sInf S ∧ (f n)^[sInf S] 1 = 1 at hs
  change sInf S = p
  by_contra hneq
  exact hmin (sInf S) hs.1 (lt_of_le_of_ne hle hneq) hs.2

private def tcode : Array ℕ := #[301966703078715126555809567136737825750598942402082366069312706287811170837201131723948142138173359950249134752588939710896834022201714836482898643475019397998490491291481642335021657756261804867867367384523000969961718939648, 706019273610437181048739646044810267576469466470887290786813434240962314136716175983157452750299034192202384923320220415801256840700562261270937950944566242289307980430846888608887957448430117559405770320526484161375534962751091308744285698, 1176692496477414250822713682630032180283619759810502370408311854570978479897382251610240712527122325590849375585388945445789964065351026317817947197643598382569683673612993189371600614429623214811949464520296162603293402959811139380770242560, 1568931363253092377118550253264588940396627310436608889033423340432172374463918188641527807657345139807431115999190829903298158789420530239363907193801121815788321568339719369934902382373017786942064596016162514093667933171397652603239137280, 60784745717397670729073768909072330711949587495674343652383468966685550740748241865887760817665219586415529307916938895003703190003546691563462439973883258564913250163120155612276342857898029950284001519752250355305143356419296753666, 2484125526726622298685004109173354240426781022293879744428256706673751794017215322610988751612697113368113832964387351948256411518636776087153277642221246811815254485036846921230466576226170289096648667914429830899358405667435458352377667398, 2902507541549818809490494270517550089619162682696429643377867748482327255101484647947116957188008837732290790575714426046752388525659592289245727347476011124164102606722218727467510654569724278647310674980252838845395231679446446649060098048, 98191169686684863931685230348925515198248587656639599118063377410972262392163276119635164800017220754787109125623093988604724621456458124165112145082509783788036947204310567711459117129848483747468620974019953642114328316843927723594, 3686982165680573514794671891165517042296209070755825078321424768256455705111230277028029197650645577379427356920484359682868955608684426446827198800660720217624524918662990607047717769909166103153665706120588328147923369757770347754167402242, 4053053433768253877667896055789097237915114829302980818448753930814695775569874600231627278042325167495238162482274329881975936962764894566850840105782563792433175491198312350647936274046526656091401690991334394478599739217609028587608545902, 131701905098364689032192829744767028391485264805510788965869745679911740362437279306758566910033876480752388345506454753841211463448245276747351278402480864708322150110071201666221933530413132115926849128217081617159926159372738573930, 4942153793894254576539259384375984458819910985481306556949435796438596690483756887151384256469605001611563855665538201188030438293062875924725105214663511992073679336638862180752922518187071632153154195600514528981263268044217163420845170448, 4784287363067008938733034743238976053803961295047692884914411930014987065106347328587312000769940692624979714753739616662628662325844961167771165228872170706806200366260103269973927060671651406081735876766893067163760978525102, 5805047449117878876803591399296021879342879640400344156479296399257805519367434825122147001060549272425482453954201737778283084400324316548782241906384136971890998180182156481063796467452644833663803542938182620822266771702654927541077253682, 6197250592635018429973113544666135467589174115512529125773864545515851914951799224540354628323831563882066768852860919351881102480327689909831657177113979486801472418979204596238840992530380371540349416164401291713352748677608212071381318834, 106820051605321276514094845248705771229626596008314895347509536082827128216700057903870620193042694205574933315363128006658022447754458324907812382127744080490]
private def code (i : ℕ) : ℕ := tcode.getD (i/32) 0 / 2^(25*(i%32)) % 2^25
private def p (n : ℕ) : ℕ := code n % 256
private def j (n : ℕ) : ℕ := code n / 256 % 512
private def q (n : ℕ) : ℕ := code n / 131072
private def recOK (m k : ℕ) : Prop := firstReturn (f m) k 1 = true
private instance (m k : ℕ) : Decidable (recOK m k) :=
  inferInstanceAs (Decidable (firstReturn (f m) k 1 = true))
private def row (n : ℕ) : Prop :=
  if j n = 0 then (2*n-1).Prime else
  2 ≤ j n ∧ j n < n ∧ p n ≤ q n ∧ 0 < p n ∧ (f n)^[p n] 1 = 1
private instance (n : ℕ) : Decidable (row n) :=
  inferInstanceAs (Decidable (if j n = 0 then (2*n-1).Prime else
    2 ≤ j n ∧ j n < n ∧ p n ≤ q n ∧ 0 < p n ∧ (f n)^[p n] 1 = 1))

private theorem row_sound (n : ℕ) (h : row n) (rec : j n ≠ 0 → recOK (j n) (q n))
    (hr : ∀ i : ℕ, 2 ≤ i → i < n → per i < per n) : (2*n-1).Prime := by
  by_cases hh : j n = 0
  · simpa only [row, if_pos hh] using h
  · have hn := h
    simp only [row, if_neg hh] at hn
    obtain ⟨hlo,hhi,hpq,hp,he⟩ := hn
    have hb : per n ≤ p n := Nat.sInf_le (s := {x : ℕ | 0 < x ∧ (f n)^[x] 1 = 1}) ⟨hp,he⟩
    have hr' := hr (j n) hlo hhi
    rw [per_eq (j n) (q n) (rec hh)] at hr'
    exact False.elim ((not_lt_of_ge ((hb.trans hpq))) hr')
private def IsRecordCert (n : ℕ) : Prop := n ∈ ([4, 6, 10, 12, 15, 19, 24, 27, 30, 34, 36, 40, 42, 52, 54, 66, 70, 75, 82, 84, 87, 90, 96, 100, 106, 114, 120, 132, 136, 147, 156, 159, 174, 180, 184, 187, 190, 192, 195, 210, 222, 232, 234, 240, 244, 246, 252, 255, 262, 271, 274, 279, 282, 294, 300, 304, 307, 310, 324, 327, 330, 339, 351, 355, 360, 372, 376, 379, 387, 394, 399, 412, 414, 420, 427, 430, 432, 439, 442, 444, 454, 471, 474, 484, 492, 496] : List ℕ)
private instance (n : ℕ) : Decidable (IsRecordCert n) := inferInstanceAs (Decidable (n ∈ ([4, 6, 10, 12, 15, 19, 24, 27, 30, 34, 36, 40, 42, 52, 54, 66, 70, 75, 82, 84, 87, 90, 96, 100, 106, 114, 120, 132, 136, 147, 156, 159, 174, 180, 184, 187, 190, 192, 195, 210, 222, 232, 234, 240, 244, 246, 252, 255, 262, 271, 274, 279, 282, 294, 300, 304, 307, 310, 324, 327, 330, 339, 351, 355, 360, 372, 376, 379, 387, 394, 399, 412, 414, 420, 427, 430, 432, 439, 442, 444, 454, 471, 474, 484, 492, 496] : List ℕ)))
private def haveRec (n : ℕ) : Prop := j n = 0 ∨ IsRecordCert (j n)
private instance (n : ℕ) : Decidable (haveRec n) := inferInstanceAs (Decidable (j n = 0 ∨ IsRecordCert (j n)))
private def trecordP : Array ℕ := #[88835797822992836102429300535164029447699048739771562544320082642258866436478529261015452533402831979038823778862024154626452180301872754808117314044319519784583472455048478718229107970704849219260962141913647098531619922771968, 99508774873224319981714859094145175859086393131862846401445315269241151918611416526718083392723958722692338894527687478630656246869690521297244527542710646420300365824, 210237263660030755674990505194301095998562270555697969547313024290909027505823220808101919202396619692425389607975798838639444792675484632732443477366450252104839909194808350290988035303028794851328, 248970934132859577510744471821469669060746774100265443139137810826684996883239522616612653173534745401471734500187704693272770727618226400884996427106807363576317231993096031889784880, 15699062949344768752226890877933146611891196202294900781874007135024047441125683940488281838304797237747814076638487744625663357066649297981731686338383752161716051869665266100350666907618008125915124485400644396506390066099556506927104, 562626719545621295315387242208208890874979120284549156975774754325619814847298636557621654294499454893559584785201013267008399212667409853158368561037155653896821058346437832532940303683868568033156824782453084641256572740173824, 657384903890146987157961743237830290350015060043156905503977875598494170181990945368680967178363996429588770477941757392052195966374008014591843556177433591978785821844940676623957450846933754451854659163438292501076877644922976, 25237734108440324449782473341570036633317851458974263006888289272967093324528239691724545930690143937717994700082566159143198408791924200753920670916374790664912784934283434915149816655903799103237657492073579049584274202254623585075200, 658743426134763034448304110580333243418501109715786942496453972440752393957707724195504095185442032519423622392049699974663665348939821949336208849500237024666331601308366930630174988596866709454848, 571254077975916903903765863412191430849694954947761096450211005700530019681421249460409172390336118285361186680493380305971158145306159291226939694970110073617099259904, 34776405267535880147337140541560057237754246783414004089514765651783541340174842253811676374248415637447259139599796409663402945222955783317730925435845150539972813584819174961018950954089462649977455109119609589893225130532007049166848, 29628446262855607058661379336604065954826658153975419880686740658701554976072978678987386774700085794908909651474945996460894195070691479926942131051338092028723978865931626164792883644088916986329607176192, 1225934009957302221801524079515414188517087092907241716498088112719608995074608891755078712428991027756672770612771710435717740701832744774312220578503294135456233460895827179516828621446127736947087801120880477130530742125723648, 1167750170143739951106061284372655323150957171586777531925427490911016435356382395913384108074507790315428066069535038311334746813095500935754012327583366073434839084239750367331957731941885253072616531451956953088, 1107249588609495313221617715966365390838439949013358320977232201717458684170729399985437883776940247763871657002921175579202698097813719193292315655752599745411915523097368683568007808659630132822016, 640397969765553330234667954657248055683945320198869468821352227449699271485018436585808538470786805251077282641164669812736]
private def recordP (i : ℕ) : ℕ := trecordP.getD (i/32) 0 / 2^(25*(i%32)) % 2^25
private def agrees (n : ℕ) : Prop := q n = recordP (j n)
private instance (n : ℕ) : Decidable (agrees n) := inferInstanceAs (Decidable (q n = recordP (j n)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row0 : ∀ i : Fin 24, row (i.val + 2) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row1 : ∀ i : Fin 24, row (i.val + 26) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row2 : ∀ i : Fin 24, row (i.val + 50) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row3 : ∀ i : Fin 24, row (i.val + 74) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row4 : ∀ i : Fin 24, row (i.val + 98) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row5 : ∀ i : Fin 24, row (i.val + 122) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row6 : ∀ i : Fin 24, row (i.val + 146) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row7 : ∀ i : Fin 24, row (i.val + 170) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row8 : ∀ i : Fin 24, row (i.val + 194) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row9 : ∀ i : Fin 24, row (i.val + 218) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row10 : ∀ i : Fin 24, row (i.val + 242) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row11 : ∀ i : Fin 24, row (i.val + 266) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row12 : ∀ i : Fin 24, row (i.val + 290) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row13 : ∀ i : Fin 24, row (i.val + 314) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row14 : ∀ i : Fin 24, row (i.val + 338) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row15 : ∀ i : Fin 24, row (i.val + 362) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row16 : ∀ i : Fin 24, row (i.val + 386) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row17 : ∀ i : Fin 24, row (i.val + 410) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row18 : ∀ i : Fin 24, row (i.val + 434) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row19 : ∀ i : Fin 24, row (i.val + 458) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem row20 : ∀ i : Fin 19, row (i.val + 482) := by decide +kernel
private theorem rowAll (n : ℕ) (hl : 2 ≤ n) (hu : n < 501) : row n := by
  by_cases cut242 : n < 242
  ·
    by_cases cut122 : n < 122
    ·
      by_cases cut50 : n < 50
      ·
        by_cases cut26 : n < 26
        ·
          let x : Fin 24 := ⟨n-2, by omega⟩
          have e : x.val + 2 = n := by dsimp [x] <;> omega
          exact e ▸ row0 x
        ·
          let x : Fin 24 := ⟨n-26, by omega⟩
          have e : x.val + 26 = n := by dsimp [x] <;> omega
          exact e ▸ row1 x
      ·
        by_cases cut74 : n < 74
        ·
          let x : Fin 24 := ⟨n-50, by omega⟩
          have e : x.val + 50 = n := by dsimp [x] <;> omega
          exact e ▸ row2 x
        ·
          by_cases cut98 : n < 98
          ·
            let x : Fin 24 := ⟨n-74, by omega⟩
            have e : x.val + 74 = n := by dsimp [x] <;> omega
            exact e ▸ row3 x
          ·
            let x : Fin 24 := ⟨n-98, by omega⟩
            have e : x.val + 98 = n := by dsimp [x] <;> omega
            exact e ▸ row4 x
    ·
      by_cases cut170 : n < 170
      ·
        by_cases cut146 : n < 146
        ·
          let x : Fin 24 := ⟨n-122, by omega⟩
          have e : x.val + 122 = n := by dsimp [x] <;> omega
          exact e ▸ row5 x
        ·
          let x : Fin 24 := ⟨n-146, by omega⟩
          have e : x.val + 146 = n := by dsimp [x] <;> omega
          exact e ▸ row6 x
      ·
        by_cases cut194 : n < 194
        ·
          let x : Fin 24 := ⟨n-170, by omega⟩
          have e : x.val + 170 = n := by dsimp [x] <;> omega
          exact e ▸ row7 x
        ·
          by_cases cut218 : n < 218
          ·
            let x : Fin 24 := ⟨n-194, by omega⟩
            have e : x.val + 194 = n := by dsimp [x] <;> omega
            exact e ▸ row8 x
          ·
            let x : Fin 24 := ⟨n-218, by omega⟩
            have e : x.val + 218 = n := by dsimp [x] <;> omega
            exact e ▸ row9 x
  ·
    by_cases cut362 : n < 362
    ·
      by_cases cut290 : n < 290
      ·
        by_cases cut266 : n < 266
        ·
          let x : Fin 24 := ⟨n-242, by omega⟩
          have e : x.val + 242 = n := by dsimp [x] <;> omega
          exact e ▸ row10 x
        ·
          let x : Fin 24 := ⟨n-266, by omega⟩
          have e : x.val + 266 = n := by dsimp [x] <;> omega
          exact e ▸ row11 x
      ·
        by_cases cut314 : n < 314
        ·
          let x : Fin 24 := ⟨n-290, by omega⟩
          have e : x.val + 290 = n := by dsimp [x] <;> omega
          exact e ▸ row12 x
        ·
          by_cases cut338 : n < 338
          ·
            let x : Fin 24 := ⟨n-314, by omega⟩
            have e : x.val + 314 = n := by dsimp [x] <;> omega
            exact e ▸ row13 x
          ·
            let x : Fin 24 := ⟨n-338, by omega⟩
            have e : x.val + 338 = n := by dsimp [x] <;> omega
            exact e ▸ row14 x
    ·
      by_cases cut434 : n < 434
      ·
        by_cases cut386 : n < 386
        ·
          let x : Fin 24 := ⟨n-362, by omega⟩
          have e : x.val + 362 = n := by dsimp [x] <;> omega
          exact e ▸ row15 x
        ·
          by_cases cut410 : n < 410
          ·
            let x : Fin 24 := ⟨n-386, by omega⟩
            have e : x.val + 386 = n := by dsimp [x] <;> omega
            exact e ▸ row16 x
          ·
            let x : Fin 24 := ⟨n-410, by omega⟩
            have e : x.val + 410 = n := by dsimp [x] <;> omega
            exact e ▸ row17 x
      ·
        by_cases cut458 : n < 458
        ·
          let x : Fin 24 := ⟨n-434, by omega⟩
          have e : x.val + 434 = n := by dsimp [x] <;> omega
          exact e ▸ row18 x
        ·
          by_cases cut482 : n < 482
          ·
            let x : Fin 24 := ⟨n-458, by omega⟩
            have e : x.val + 458 = n := by dsimp [x] <;> omega
            exact e ▸ row19 x
          ·
            let x : Fin 19 := ⟨n-482, by omega⟩
            have e : x.val + 482 = n := by dsimp [x] <;> omega
            exact e ▸ row20 x
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec0 : ∀ i : Fin 64, haveRec (i.val + 2) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec1 : ∀ i : Fin 64, haveRec (i.val + 66) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec2 : ∀ i : Fin 64, haveRec (i.val + 130) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec3 : ∀ i : Fin 64, haveRec (i.val + 194) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec4 : ∀ i : Fin 64, haveRec (i.val + 258) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec5 : ∀ i : Fin 64, haveRec (i.val + 322) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec6 : ∀ i : Fin 64, haveRec (i.val + 386) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem haveRec7 : ∀ i : Fin 51, haveRec (i.val + 450) := by decide +kernel
private theorem haveRecAll (n : ℕ) (hl : 2 ≤ n) (hu : n < 501) : haveRec n := by
  by_cases cut258 : n < 258
  ·
    by_cases cut130 : n < 130
    ·
      by_cases cut66 : n < 66
      ·
        let x : Fin 64 := ⟨n-2, by omega⟩
        have e : x.val + 2 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec0 x
      ·
        let x : Fin 64 := ⟨n-66, by omega⟩
        have e : x.val + 66 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec1 x
    ·
      by_cases cut194 : n < 194
      ·
        let x : Fin 64 := ⟨n-130, by omega⟩
        have e : x.val + 130 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec2 x
      ·
        let x : Fin 64 := ⟨n-194, by omega⟩
        have e : x.val + 194 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec3 x
  ·
    by_cases cut386 : n < 386
    ·
      by_cases cut322 : n < 322
      ·
        let x : Fin 64 := ⟨n-258, by omega⟩
        have e : x.val + 258 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec4 x
      ·
        let x : Fin 64 := ⟨n-322, by omega⟩
        have e : x.val + 322 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec5 x
    ·
      by_cases cut450 : n < 450
      ·
        let x : Fin 64 := ⟨n-386, by omega⟩
        have e : x.val + 386 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec6 x
      ·
        let x : Fin 51 := ⟨n-450, by omega⟩
        have e : x.val + 450 = n := by dsimp [x] <;> omega
        exact e ▸ haveRec7 x
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees0 : ∀ i : Fin 64, agrees (i.val + 2) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees1 : ∀ i : Fin 64, agrees (i.val + 66) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees2 : ∀ i : Fin 64, agrees (i.val + 130) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees3 : ∀ i : Fin 64, agrees (i.val + 194) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees4 : ∀ i : Fin 64, agrees (i.val + 258) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees5 : ∀ i : Fin 64, agrees (i.val + 322) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees6 : ∀ i : Fin 64, agrees (i.val + 386) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem agrees7 : ∀ i : Fin 51, agrees (i.val + 450) := by decide +kernel
private theorem agreesAll (n : ℕ) (hl : 2 ≤ n) (hu : n < 501) : agrees n := by
  by_cases cut258 : n < 258
  ·
    by_cases cut130 : n < 130
    ·
      by_cases cut66 : n < 66
      ·
        let x : Fin 64 := ⟨n-2, by omega⟩
        have e : x.val + 2 = n := by dsimp [x] <;> omega
        exact e ▸ agrees0 x
      ·
        let x : Fin 64 := ⟨n-66, by omega⟩
        have e : x.val + 66 = n := by dsimp [x] <;> omega
        exact e ▸ agrees1 x
    ·
      by_cases cut194 : n < 194
      ·
        let x : Fin 64 := ⟨n-130, by omega⟩
        have e : x.val + 130 = n := by dsimp [x] <;> omega
        exact e ▸ agrees2 x
      ·
        let x : Fin 64 := ⟨n-194, by omega⟩
        have e : x.val + 194 = n := by dsimp [x] <;> omega
        exact e ▸ agrees3 x
  ·
    by_cases cut386 : n < 386
    ·
      by_cases cut322 : n < 322
      ·
        let x : Fin 64 := ⟨n-258, by omega⟩
        have e : x.val + 258 = n := by dsimp [x] <;> omega
        exact e ▸ agrees4 x
      ·
        let x : Fin 64 := ⟨n-322, by omega⟩
        have e : x.val + 322 = n := by dsimp [x] <;> omega
        exact e ▸ agrees5 x
    ·
      by_cases cut450 : n < 450
      ·
        let x : Fin 64 := ⟨n-386, by omega⟩
        have e : x.val + 386 = n := by dsimp [x] <;> omega
        exact e ▸ agrees6 x
      ·
        let x : Fin 51 := ⟨n-450, by omega⟩
        have e : x.val + 450 = n := by dsimp [x] <;> omega
        exact e ▸ agrees7 x
set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
private theorem recordSound (m : ℕ) (hm : IsRecordCert m) : recOK m (recordP m) := by
  unfold IsRecordCert at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem solution : OMA.R_oeis_a179481_R1.H1 := by
  intro n hn hb hr
  have ht : n < 501 := by omega
  apply row_sound n (rowAll n hn ht) _ hr
  intro hz
  have hm := (haveRecAll n hn ht).resolve_left hz
  have he : q n = recordP (j n) := agreesAll n hn ht
  rw [he]
  exact recordSound _ hm
end Dec02A179481
theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 := Dec02A179481.solution
