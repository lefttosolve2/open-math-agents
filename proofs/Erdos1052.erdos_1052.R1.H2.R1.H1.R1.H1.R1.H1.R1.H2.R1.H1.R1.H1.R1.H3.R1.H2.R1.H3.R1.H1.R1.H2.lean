import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
Adapted from the merged Apache-2.0 proof in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3.lean.
The dyadic search and tail estimates build on work by @aroth01, @Raimo33 and @Saevarl.
The initial list includes the prescribed primes and their forced divisors.
-/
namespace OMA.Forced6143Branch2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. Kernel-evaluated search functions.

def P47 : ℕ := 307444891294245705
def P97 : ℕ := 1152783981972759212376551073665878035
def NGAP_CAP : ℕ := 170141183460469231731687303715884105728

def MN0 : ℕ := 13803492693581127574869511724554050904902217944340773110325048447598592
def MD0 : ℕ := 12735221875782361632346668674483447062915938651074492134639552640840625
def MN1 : ℕ := 862718293348820473429344482784628181556388621521298319395315527974912
def MD1 : ℕ := 849014791718824108823111244965563137527729243404966142309303509389375
def MN2 : ℕ := 13479973333575319897333507543509815336818572211270286240551805124608
def MD2 : ℕ := 13476425265378160457509702301040684722662368942935970512846087450625
def MN3 : ℕ := 3291009114642412084309938365114701009965471731267159726697218048
def MD3 : ℕ := 3290946340751687535411404713318848528122678618543582542819557375
def MN4 : ℕ := 50216813883093446110686315385661331328818843555712276103168
def MD4 : ℕ := 50216622274382963842395738358416854018809470031946021863425
def MN5 : ℕ := 191561942608236107294793378393788647952342390272950272
def MD5 : ℕ := 191561942429830145540394892705190884436393380833918975
def MN6 : ℕ := 178405961588244985132285746181186892047843328
def MD6 : ℕ := 178405961588244984977543240117592853078605825
def MN7 : ℕ := 154742504910672534362390528
def MD7 : ℕ := 154742504910672534362390527

def smallCompBase (v : ℕ) : Bool :=
  cond (Nat.blt 97 v) (not (Nat.beq (Nat.gcd v P97) 1))
    (cond (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v P47) 1))
      (cond (Nat.blt 7 v) (not (Nat.beq (Nat.gcd v 105) 1)) false))

-- The table entries are divisor witnesses. Only a verified proper gcd can remove a candidate.
def witnessTable (k : ℕ) : ℕ :=
  (cond (Nat.blt k 30)
    (cond (Nat.blt k 15)
      (cond (Nat.blt k 7)
        (cond (Nat.blt k 3)
          (cond (Nat.blt k 1)
            1
            (cond (Nat.blt k 2)
              24142595794871768569392723605608178200030397085184650464815625241275808072666392104317360109904698537
              5844505865014495705793762264405598559741648737173041407558892100283074610978145039267469861508970705749950009996291241466647748281198249718603579232588688979583717747))
          (cond (Nat.blt k 5)
            (cond (Nat.blt k 4)
              793145355602829797210547074128738742728061954294193663751622392229404591051086537809953677187186588743981791760384618908439433905519820183
              115828824402846961539590742318275716467008845711993251234854747003088496464328650078350493176351163186867412869788192220863875273746211685574322656048738811483)
            (cond (Nat.blt k 6)
              3352175891484276138458369446632794004027005789337287981806892635731956401073781288523
              159632958404010161142104993854278914957443852366674395425892297021468299122012123504610548862694802968363725737856411482262120108467783557538830263)))
        (cond (Nat.blt k 11)
          (cond (Nat.blt k 9)
            (cond (Nat.blt k 8)
              3021211419647776800328227710914753200385120473224025844309117728710174355117892812882157629838467219163216441456230160847411542543129
              1520993266342870413925413976926792416036384971050760603935623452649050640876400328288326847238085714488961266998125744815614156541979056434345379)
            (cond (Nat.blt k 10)
              1110966123317632239808229331475470814116464032051135116862078871739807809717662241948834457446184732254355788079692109119641080957518652397058921
              50553362881499578795397487495579663519641735708888720850256863626063112109623401661474911535635521479653034943488635779879))
          (cond (Nat.blt k 13)
            (cond (Nat.blt k 12)
              25844335631283398105296915358605050513170953244204263413683457602665464108543261813892025657168870963996804893519373141273742433252852849013
              67977498207658597002823733414833659298778047863211782920823887738206292327089178019903318180441605939412023079385481638719187)
            (cond (Nat.blt k 14)
              846775089409215280305394873846082517700549128619354819362977202060730720081787221168550227197670015588145832886374934812958433
              9515674141453642074272010039573307586147369644680317138799570386210229099482870209452245060236317722113331464596478487))))
      (cond (Nat.blt k 22)
        (cond (Nat.blt k 18)
          (cond (Nat.blt k 16)
            2252599288695098163363250624151208318373535510224723270765105278174446736098619015708134865162462992298304150470785280642910366179503847822182748486201515942644766586066313289
            (cond (Nat.blt k 17)
              818295049479259193029585410333267988194554515418921903218417669042282515938350055672898367338054812905108954555977666625257440925650600903
              39119316097485819622296593234177329898227544575751107434777398866156549436420626831403445630319794838778277443))
          (cond (Nat.blt k 20)
            (cond (Nat.blt k 19)
              2976366455000711962677025938019777068919485013376742971890232830474693767759291233252918517491035262121446452717157950737454821131185380560623543
              1510617222203044144856289070534744059213590442819949605198994349353752655370210090049313696387032723852631057040513)
            (cond (Nat.blt k 21)
              9118992203819728907655640450676074392171608091719706134221785292645183508391987413363751598043194997185239367199408688476011380659224047925895009
              6320007559542568648962773745046069715176452521774823498974290903772086667788997817951041185854363734360284690215346953222785213643172638671830315579478013506451119155454385444859)))
        (cond (Nat.blt k 26)
          (cond (Nat.blt k 24)
            (cond (Nat.blt k 23)
              124836342110580117239458092932530527154948315914908007079407687972594475877118693252359216539512318632650633626277151325185773
              6240597378106022108388042494298121884142556088823305935009546467328848364189096007071321530950274777588494625988985876437884064953)
            (cond (Nat.blt k 25)
              435849186185199234120688802906965801876039119313782820189188457351495994087959676822888495361149026778984467079297492865960015709564211
              99962537705616111280697353977695945478244603666797265836421585816106929839937320262873506711151427880836468311315353913723067817296440808312657))
          (cond (Nat.blt k 28)
            (cond (Nat.blt k 27)
              65373493243918931222579746567953412019638083995870622317914327865955066148972523806347731814118355080038606424497645757435088716142481930480093724091
              178432999452490276215905008580928616170738066879771369606877997138043239295587167834840364483283032909)
            (cond (Nat.blt k 29)
              3464907591470865408335585738328312516293059351919673498287250575055551760308645310181511320861287338593866336196878294216789349226145006536257
              1022716718622843521526911760962420869508563304678820270566867009717204675009721869945443221256825854321827951002702254400651)))))
    (cond (Nat.blt k 45)
      (cond (Nat.blt k 37)
        (cond (Nat.blt k 33)
          (cond (Nat.blt k 31)
            1336324136626628860788211880707914297349192314127588873753302162312542233278306922679009191574381596764598541981052219397096461301
            (cond (Nat.blt k 32)
              37002947122230958720842908482667631581559361363154728449962129229634391119657472697825424484032472011273913870186117306544521791
              116152142590932370389571402606451827593508439446236324947993528563345366406545342133377258645517718242747772761544799914945828653208442806908539))
          (cond (Nat.blt k 35)
            (cond (Nat.blt k 34)
              14978122910516508285702323868589497900034873113942227808609580951186180944131587142184374406546833
              2290936468915736985839749012504347584846183794940569497300689090703913746141083303735487907184529267825119203)
            (cond (Nat.blt k 36)
              631449542034419639704783900636740296643410143962859583714222186370465413658443556905951417351367429460742698323114384560904913809312291865501253644778400689
              158317543442947934380310373262702299651642255754853329021069884755034907301227988338867928898930276335875242650032493756104159856399063594435154801917173)))
        (cond (Nat.blt k 41)
          (cond (Nat.blt k 39)
            (cond (Nat.blt k 38)
              6745013122880783793610905803942334925905759646045377305280711366424426629238099004159784071444149113906341670952435517874523158025852909
              2831097302965697502197024518999072770110044471662164207705837875085795985721491133472814010221735192123049023977229297975843283)
            (cond (Nat.blt k 40)
              36611425657947503704739497504455811378525337663667040775694881858442849672042251039431483947640043419433851942450069279255007177337943
              25387623674195105666703648265895671528935162783023354597504168585349465658205457493644992219880951020685829213862691260343841899608181651720467))
          (cond (Nat.blt k 43)
            (cond (Nat.blt k 42)
              30311883394326390930213589141621723049490697090926716561345834246851362622674810813543896322343570642541728632933436393
              9178563683229140990942609052825108543352115724496692874954549181068679498993106901637566145628560816664796784101433)
            (cond (Nat.blt k 44)
              2264771439856425382606958516973664229589001204465272892249927227719168822497687765178155130193573899917519
              17932861238415534244041675711091181269145017631608617798745618741162475096929729552407673097525837922995046074652573436811))))
      (cond (Nat.blt k 53)
        (cond (Nat.blt k 49)
          (cond (Nat.blt k 47)
            (cond (Nat.blt k 46)
              57360229981355387916308997919718466222970972005269669234388784109050168395244632566470846211156330778953708671047070906653302644823879565659
              815085573662650641595312853418961064176636271836902325681733788981739370483108648387483465133811778604803185804983236790841390998504827147745708290797614150905257)
            (cond (Nat.blt k 48)
              1234895546243379263674594376715767506148171187509193739524941273667228210402742856545903587657622664225600432981734667175306207340109
              2967033874104626840223373417902511460384870323055273459875020223881414637372258327691596519928656496755037365530074903210342259227537))
          (cond (Nat.blt k 51)
            (cond (Nat.blt k 50)
              8686887342547387531742766602911678078429133982742496516321930153458735012603645354953001997765182537920542838824901149836355932044225468469
              9385703402697981250239090314097695045262152224570348408045433483409127154019659719438577700920013348740022492417630991059437287902051703052042936231811139508533)
            (cond (Nat.blt k 52)
              44613074747120915476839292811034161435266899079872867045698576292320224984154854470870444126723712342699
              94372600579161152895023481250879860568940991272604008435702987148883931853583402307614333525666228943001031129622268421425846617873967231049828956551)))
        (cond (Nat.blt k 57)
          (cond (Nat.blt k 55)
            (cond (Nat.blt k 54)
              50062209082890912897920529255548896704025935096627802804595177368478210908563676150777831543703390256744652108286593
              15369860037542840461109945537803857806630732579159358992421444940590582990547863247206256342951284582814013718527159982499567290480716123409999918695224692139003846919208123079)
            (cond (Nat.blt k 56)
              14694294005130857518257733475753474681899459234816154231132250301827623392909098050916575209164854320629380819193587278273813981624212253
              3792813612054494405906770663974686390467473105395928830673035735216157822959267004307430530391560401221075251987285178633))
          (cond (Nat.blt k 59)
            (cond (Nat.blt k 58)
              201229809299051457493674381890042338346305673242518431367346682770118965386203137128276025345724629337488255023473
              26810656949541277665593455938443124481918366543297654468204556888354794787183280059535846049583380007566311081573082650920243952532612321551239)
            (cond (Nat.blt k 60)
              9817022686019210840854412515487875115534585676556203280527080487764909486138500208991529459220907406040596967068938773
              878280641718390775538258030055648761676841922003355841744251099643867540931487734444005380320808937691044823526295960176108610354977934410438748080162174644812038959533606716649563865790730814627647258065108704430420713626972818116734646686565736546900242871090999651021851736608634727760553766045541107390611300049250038379293808745304792941834297412872486965820903))))))

def extraWitness (k : ℕ) : ℕ :=
  (cond (Nat.blt k 15)
    (cond (Nat.blt k 7)
      (cond (Nat.blt k 3)
        (cond (Nat.blt k 1)
          1
          (cond (Nat.blt k 2)
            1
            1))
        (cond (Nat.blt k 5)
          (cond (Nat.blt k 4)
            1
            1)
          (cond (Nat.blt k 6)
            1
            1)))
      (cond (Nat.blt k 11)
        (cond (Nat.blt k 9)
          (cond (Nat.blt k 8)
            1721
            1)
          (cond (Nat.blt k 10)
            1
            1))
        (cond (Nat.blt k 13)
          (cond (Nat.blt k 12)
            311513
            1)
          (cond (Nat.blt k 14)
            1
            1))))
    (cond (Nat.blt k 23)
      (cond (Nat.blt k 19)
        (cond (Nat.blt k 17)
          (cond (Nat.blt k 16)
            1
            181)
          (cond (Nat.blt k 18)
            1
            1))
        (cond (Nat.blt k 21)
          (cond (Nat.blt k 20)
            1
            1)
          (cond (Nat.blt k 22)
            73279
            1)))
      (cond (Nat.blt k 27)
        (cond (Nat.blt k 25)
          (cond (Nat.blt k 24)
            401
            1)
          (cond (Nat.blt k 26)
            35909
            1))
        (cond (Nat.blt k 29)
          (cond (Nat.blt k 28)
            137
            1)
          (cond (Nat.blt k 30)
            331
            1)))))

def properGcd (v divisor : ℕ) : Bool :=
  let g := Nat.gcd v divisor
  and (Nat.blt 1 g) (Nat.blt g v)

def compositeHint (v : ℕ) : Bool :=
  and (Nat.ble 19321 v)
    (or (properGcd v (witnessTable (Nat.mod v 61)))
      (properGcd v (extraWitness (Nat.mod v 31))))

def smallComp (v : ℕ) : Bool := or (smallCompBase v) (compositeHint v)

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (or (Nat.beq v 47) (Nat.beq v 6143))
def isMust (v : ℕ) : Bool := or (Nat.beq v 61) (Nat.beq v 43)
def mustKill (N Pi : ℕ) : Bool := or (and (Nat.blt 61 N) (not (Nat.beq (Nat.mod Pi 61) 0))) (and (Nat.blt 43 N) (not (Nat.beq (Nat.mod Pi 43) 0)))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def genLeaf (N : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | Nat.succ y =>
    cond (and (Nat.blt N (Nat.succ y)) (Nat.blt (Nat.succ y) (Nat.mul 2 N)))
      (cond (smallComp y) acc (y :: acc))
      acc

def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc => genLeaf N acc (Nat.mul pw w)
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

def dead (_fu ng : ℕ) (F : List ℕ) (v : ℕ) : Bool :=
  or (Nat.blt v ng) (or (isBad v) (memB v F))

def firstLive (fu ng : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu ng F v) (firstLive fu ng F r) (some (v, r))

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def isClosed (y : ℕ) : Bool := Nat.beq y 547

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def insOQ (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: t => cond (Nat.blt e.1 a.1) (e :: a :: t) (a :: insOQ e t)

def sortOQ : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => insOQ e (sortOQ t)

def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (Nat.succ r))

def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

def mPair (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 524287)
    (cond (Nat.ble N 127)
      (cond (Nat.ble N 31) (MN0, MD0) (MN1, MD1))
      (cond (Nat.ble N 8191) (MN2, MD2)
        (cond (Nat.ble N 131071) (MN3, MD3) (MN4, MD4))))
    (cond (Nat.ble N 2305843009213693951)
      (cond (Nat.ble N 2147483647) (MN5, MD5) (MN6, MD6))
      (cond (Nat.ble N 618970019642690137449562111) (MN7, MD7) (Nat.succ N, Nat.sub N 3)))

def minNat (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def maxNat (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def ngap (Pi S : ℕ) : ℕ :=
  minNat (Nat.succ (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S)))) NGAP_CAP

def pow2Go (n : ℕ) : List ℕ → ℕ → ℕ
  | [], p => p
  | s :: rest, p =>
    cond (Nat.ble (Nat.mul p s) n) (pow2Go n rest (Nat.mul p s)) (pow2Go n rest p)

def pow2Of (n : ℕ) : ℕ :=
  pow2Go n [18446744073709551616, 4294967296, 65536, 256, 16, 4, 2] 1

def fuGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, fu, _ => fu
  | Nat.succ k, fu, p256 =>
    cond (Nat.ble (Nat.mul 2 n) p256) fu (fuGo n k (Nat.succ fu) (Nat.mul 256 p256))

def fuOf (n : ℕ) : ℕ := fuGo n 16 1 256

def liftQAux (N v1 : ℕ) : ℕ := cond (Nat.blt N v1) v1 (Nat.mul 2 v1)

def liftQ (N PN q pq : ℕ) : ℕ :=
  cond (Nat.blt N (Nat.mul 2 q)) (Nat.mul 2 q) (liftQAux N (Nat.mul (Nat.div PN pq) q))

def mod3Pair (Ljoint v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.mod (Nat.sub v 1) 3) 0)
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub (Nat.mul 2 v) 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (Nat.mul 2 v, Nat.sub (Nat.mul 2 v) 2))
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2))

def lowMod3Loop (N PN : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match mod3Pair 0 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num (Nat.succ N)) (Nat.mul den (Nat.sub N 1)))
      (match mod3Pair (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) (liftQ N PN q pq) with
       | (fn, fd) => lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def badSolo (F : List ℕ) (y : ℕ) : Bool :=
  or (Nat.beq (Nat.mod y 3) 0) (or (isBad y) (or (memB y F) (smallComp y)))

def gcd3Pair (F : List ℕ) (Ljoint : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2)
  | Nat.succ k, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (cond (badSolo F (Nat.sub v 1))
        (gcd3Pair F Ljoint k (Nat.mul 2 v))
        (cond (and (Nat.ble 8 (Nat.sub v 1))
              (and (or (Nat.beq Ljoint 0) (Nat.ble (Nat.mul 2 (Nat.sub v 1)) Ljoint))
                (smallComp (Nat.sub (Nat.mul 2 (Nat.sub v 1)) 1))))
          (Nat.mul 4 v, Nat.sub (Nat.mul 4 (Nat.sub v 1)) 1)
          (v, Nat.sub v 2)))

def lowGcd3Loop (N PN : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match gcd3Pair F 0 3 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num (Nat.succ N)) (Nat.mul den (Nat.sub N 1)))
      (match gcd3Pair F (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) 3 (liftQ N PN q pq) with
       | (fn, fd) => lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : Bool :=
  and (Nat.ble 8 L)
    (match mPair L with
    | (mn, md) =>
      Nat.blt
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
          (Nat.pow (Nat.succ L) (Nat.add (List.length OQ) (ledgerLeftA S))))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
          (Nat.pow (Nat.sub L 1) (Nat.add (List.length OQ) (ledgerLeftA S)))))

def lowOkBoundary (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN _ng : ℕ) : Bool :=
  and (Nat.ble 8 N)
    (match mPair N with
    | (mn, md) =>
      or
        (Nat.blt
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
            (Nat.pow (Nat.succ N) (Nat.add (List.length OQ) (ledgerLeftA S))))
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
            (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))))
        (and (Nat.beq (ledgerLeftA S) 0)
          (or (lowMod3Loop N PN (sortOQ OQ)
                (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md))
            (and (Nat.ble 0 N)
              (lowGcd3Loop N PN F (sortOQ OQ)
                (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md))))))

def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def isHole : List Hole → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

def search (holes : List Hole) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S)
      (match ngap Pi S with
      | 0 => false
      | Nat.succ ng0 =>
        cond (Nat.ble (advN N) (Nat.succ ng0))
          (match pow2Of (Nat.succ ng0), fuOf (Nat.succ ng0) with
          | 0, _ => false
          | _, 0 => false
          | Nat.succ pn0, Nat.succ fu0 =>
            or (mustKill (Nat.succ ng0) Pi)
              (or (lowOkBoundary OQ (keepGe (Nat.succ ng0) F) S Pi (Nat.succ ng0) (Nat.succ pn0) (Nat.succ ng0))
                (or (isHole holes Pi (Nat.succ ng0) S (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ ng0) F) OQ)
                  (search holes f (Nat.succ ng0) (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ ng0) F) OQ S Pi
                    (genZ (Nat.succ ng0) OQ S 7 1 (Nat.mul 2 (Nat.succ pn0)) [])))))
          (or (lowOkFast OQ S Pi (maxNat N (Nat.succ ng0)))
            (match firstLive fu (Nat.succ ng0) F l with
            | none =>
              match advN N with
              | 0 => false
              | Nat.succ n20 =>
                match advP PN (Nat.succ n20), advFu fu (Nat.succ n20) with
                | 0, _ => false
                | _, 0 => false
                | Nat.succ pn0, Nat.succ fu0 =>
                  or (mustKill (Nat.succ n20) Pi)
                    (or (lowOkBoundary OQ (keepGe (Nat.succ n20) F) S Pi (Nat.succ n20) (Nat.succ pn0) (Nat.succ ng0))
                      (or (isHole holes Pi (Nat.succ n20) S (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ n20) F) OQ)
                        (search holes f (Nat.succ n20) (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ n20) F) OQ S Pi
                          (genZ (Nat.succ n20) OQ S 7 1 (Nat.mul 2 (Nat.succ pn0)) []))))
            | some (y, r) =>
              and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
                    (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
                (or (isMust y) (search holes f N PN fu F OQ S Pi r)))))

-- Section 2. Unfolding lemmas.

theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem genLeaf_zero (N : ℕ) (acc : List ℕ) : genLeaf N acc 0 = acc := rfl
theorem genLeaf_succ (N : ℕ) (acc : List ℕ) (y : ℕ) : genLeaf N acc (y + 1) =
    cond (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) (cond (smallComp y) acc (y :: acc)) acc := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc = genLeaf N acc (pw * w) := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu ng : ℕ) (F : List ℕ) (v : ℕ) :
    dead fu ng F v = (Nat.blt v ng || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu ng : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu ng F (v :: r) = cond (dead fu ng F v) (firstLive fu ng F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem insOQ_nil (e : ℕ × ℕ) : insOQ e [] = [e] := rfl
theorem insOQ_cons (e a : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    insOQ e (a :: t) = cond (Nat.blt e.1 a.1) (e :: a :: t) (a :: insOQ e t) := rfl
theorem sortOQ_nil : sortOQ [] = [] := rfl
theorem sortOQ_cons (e : ℕ × ℕ) (t : List (ℕ × ℕ)) : sortOQ (e :: t) = insOQ e (sortOQ t) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 7) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (4374 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0) r (ledgerGo S k (r + 1)) := rfl
theorem ngap_eq (Pi S : ℕ) : ngap Pi S = minNat (2188 * S / (4374 * Pi - 2188 * S) + 1) NGAP_CAP := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl
theorem liftQ_eq (N PN q pq : ℕ) :
    liftQ N PN q pq = cond (Nat.blt N (2 * q)) (2 * q) (liftQAux N (PN / pq * q)) := rfl
theorem liftQAux_eq (N v1 : ℕ) : liftQAux N v1 = cond (Nat.blt N v1) v1 (2 * v1) := rfl
theorem mod3Pair_eq (Ljoint v : ℕ) : mod3Pair Ljoint v =
    cond (Nat.beq ((v - 1) % 3) 0)
      (cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1)) (Ljoint + 1, Ljoint - 1) (2 * v, 2 * v - 2))
      (cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1)) (Ljoint + 1, Ljoint - 1) (v, v - 2)) := rfl
theorem gcd3Pair_zero (F : List ℕ) (Ljoint v : ℕ) : gcd3Pair F Ljoint 0 v =
    cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1)) (Ljoint + 1, Ljoint - 1) (v, v - 2) := rfl
theorem gcd3Pair_succ (F : List ℕ) (Ljoint k v : ℕ) : gcd3Pair F Ljoint (k + 1) v =
    cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
      (Ljoint + 1, Ljoint - 1)
      (cond (badSolo F (v - 1))
        (gcd3Pair F Ljoint k (2 * v))
        (cond (Nat.ble 8 (v - 1) && ((Nat.beq Ljoint 0 || Nat.ble (2 * (v - 1)) Ljoint) && smallComp (2 * (v - 1) - 1)))
          (4 * v, 4 * (v - 1) - 1) (v, v - 2))) := rfl
theorem lowOkFast_eq (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : lowOkFast OQ S Pi L =
    (Nat.ble 8 L &&
      Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair L).1 * (L + 1) ^ (OQ.length + ledgerLeftA S))
        (2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 * (L - 1) ^ (OQ.length + ledgerLeftA S))) := by
  unfold lowOkFast; rcases mPair L with ⟨mn, md⟩; rfl
theorem lowOkBoundary_eq (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) :
    lowOkBoundary OQ F S Pi N PN ng =
    (Nat.ble 8 N &&
      (Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair N).1 * (N + 1) ^ (OQ.length + ledgerLeftA S))
          (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 * (N - 1) ^ (OQ.length + ledgerLeftA S)) ||
        (Nat.beq (ledgerLeftA S) 0 &&
          (lowMod3Loop N PN (sortOQ OQ) ((2 ^ 256 + 1) * 2188 * S * (mPair N).1)
              (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2) ||
            (Nat.ble 0 N &&
              lowGcd3Loop N PN F (sortOQ OQ) ((2 ^ 256 + 1) * 2188 * S * (mPair N).1)
                (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2)))))) := by
  unfold lowOkBoundary; rcases mPair N with ⟨mn, md⟩; rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; rw [he, Nat.beq_refl] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [Nat.blt_eq]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb; exact absurd hb (not_lt.mpr h)

theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := Nat.le_of_ble_eq_true hb; omega

theorem maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := Nat.le_of_ble_eq_true hb; omega

-- Section 3. The setting.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  hbad : ∀ p ∈ P, isBad p = false
  hmust : ∀ y, isMust y = true → y ∈ P
  hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_nd : (OQ.map Prod.fst).Nodup
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem prim105_coprime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : Nat.gcd p 105 = 1 := by
  have hP : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7] : List ℕ), 0 < a ∧ a ≤ 7 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim47_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p P47 = 1 := by
  have hP : P47 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim97_coprime {p : ℕ} (hp : p.Prime) (h97 : 97 < p) : Nat.gcd p P97 = 1 := by
  have hP : P97 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), 0 < a ∧ a ≤ 97 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_smallCompBase {p : ℕ} (hp : p.Prime) : smallCompBase p = false := by
  unfold smallCompBase
  cases h97 : Nat.blt 97 p
  · rw [cond_false]
    cases h47 : Nat.blt 47 p
    · rw [cond_false]
      cases h7 : Nat.blt 7 p
      · rfl
      · rw [cond_true, prim105_coprime hp (Nat.blt_eq.mp h7)]; rfl
    · rw [cond_true, prim47_coprime hp (Nat.blt_eq.mp h47)]; rfl
  · rw [cond_true, prim97_coprime hp (Nat.blt_eq.mp h97)]; rfl

theorem prime_properGcd {p : ℕ} (hp : p.Prime) (d : ℕ) : properGcd p d = false := by
  unfold properGcd
  rcases hp.eq_one_or_self_of_dvd (p.gcd d) (Nat.gcd_dvd_left p d) with h | h
  · simp only [h, show Nat.blt 1 1 = false from rfl, Bool.false_and]
  · simp only [h, blt_false.mpr (Nat.le_refl p), Bool.and_false]

theorem not_smallComp {p : ℕ} (hp : p.Prime) : smallComp p = false := by
  simp [smallComp, not_smallCompBase hp, compositeHint, prime_properGcd hp]

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu ng : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu ng F l = none → ∀ v ∈ l, dead fu ng F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu ng F r h v hv

theorem firstLive_some (fu ng : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu ng F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu ng F v = true) ∧ dead fu ng F y = false
  | [], y, r, h => by
    have h0 : firstLive fu ng F [] = none := rfl
    rw [h0] at h; exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu ng F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem nodup_keepO (y1 : ℕ) : ∀ {t : List (ℕ × ℕ)},
    (t.map Prod.fst).Nodup → ((keepO y1 t).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, nodup_keepO y1 h.2⟩
      obtain ⟨e, he, hea⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨e, ((mem_keepO y1 t e).mp he).1, hea⟩
    · rw [cond_true]; exact nodup_keepO y1 h.2

theorem mem_insOQ (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ insOQ e t ↔ x = e ∨ x ∈ t
  | [], x => by simp [insOQ_nil]
  | a :: t, x => by
    rw [insOQ_cons]
    cases Nat.blt e.1 a.1
    · rw [cond_false, List.mem_cons, List.mem_cons, mem_insOQ e t x]; tauto
    · rw [cond_true, List.mem_cons, List.mem_cons]

theorem pairwise_insOQ {e : ℕ × ℕ} : ∀ {t : List (ℕ × ℕ)},
    t.Pairwise (fun a b => a.1 < b.1) → (∀ a ∈ t, e.1 ≠ a.1) →
    (insOQ e t).Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => List.pairwise_singleton _ _
  | a :: t, h, hne => by
    rw [List.pairwise_cons] at h
    rw [insOQ_cons]
    cases hb : Nat.blt e.1 a.1
    · have hle : a.1 ≤ e.1 := blt_false.mp hb
      have hlt : a.1 < e.1 := lt_of_le_of_ne hle (Ne.symm (hne a List.mem_cons_self))
      rw [cond_false, List.pairwise_cons]
      refine ⟨fun b hb' => ?_, pairwise_insOQ h.2 (fun b hb' => hne b (List.mem_cons_of_mem _ hb'))⟩
      rcases (mem_insOQ e t b).mp hb' with rfl | hb'
      · exact hlt
      · exact h.1 b hb'
    · have hlt : e.1 < a.1 := Nat.blt_eq.mp hb
      rw [cond_true, List.pairwise_cons]
      refine ⟨fun b hb' => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hlt
      · exact lt_trans hlt (h.1 b hb')

theorem mem_sortOQ : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ sortOQ t ↔ x ∈ t
  | [], x => by simp [sortOQ_nil]
  | a :: t, x => by rw [sortOQ_cons, mem_insOQ, mem_sortOQ t x, List.mem_cons]

theorem pairwise_sortOQ : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Nodup → (sortOQ t).Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [sortOQ_cons]
    refine pairwise_insOQ (pairwise_sortOQ t h.2) fun b hb heq => ?_
    exact h.1 (List.mem_map.mpr ⟨b, (mem_sortOQ t b).mp hb, heq.symm⟩)

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]; simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqL [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqL (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 := by
  unfold isClosed; exact beq_false_iff

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. Candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw; subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_genLeaf (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ, v ∈ acc → v ∈ genLeaf N acc m
  | 0, h => h
  | y + 1, h => by
    rw [genLeaf_succ]
    cases (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [cond_false]; exact h
    · rw [cond_true]
      cases smallComp y
      · rw [cond_false]; exact List.mem_cons_of_mem _ h
      · rw [cond_true]; exact h

theorem genLeaf_bounds (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ,
    v ∈ genLeaf N acc m → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, h => Or.inl h
  | y + 1, h => by
    rw [genLeaf_succ] at h
    cases hb : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      cases hs : smallComp y
      · rw [hs, cond_false] at h
        rcases List.mem_cons.mp h with rfl | h
        · right; omega
        · exact Or.inl h
      · rw [hs, cond_true] at h; exact Or.inl h

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by rw [gen_nil]; exact acc_sub_genLeaf N acc v (pw * w) h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]; exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]; exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by rw [gen_nil] at h; exact genLeaf_bounds N acc v (pw * w) h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h; exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → (T - 1).Prime → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hTp => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
    obtain ⟨y, rfl⟩ : ∃ y, T = y + 1 := ⟨T - 1, by omega⟩
    have hg : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    rw [Nat.add_sub_cancel] at hTp ⊢
    rw [gen_nil, hEq, genLeaf_succ, hg, cond_true, not_smallComp hTp, cond_false]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hTp => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd; rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hTp
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hTp
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [cond_false]; exact h
    · rw [cond_true]; exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 7 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → (T - 1).Prime →
      T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hTp => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hTp
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hTp
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 7 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 p hp (e ▸ hcp)), fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN' (by simpa using hpp)
  rwa [Nat.add_sub_cancel] at hmem

theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu ng : ℕ} {F : List ℕ}
    (_hfu : 2 * N ≤ 256 ^ fu) (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hfX : ∀ x ∈ F, x ∈ X)
    {p : ℕ} (hp : p ∈ P) (_hpb : p + 1 < 2 * N) (hd : dead fu ng F p = true) : p ∈ X := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hlt | hd | hd
  · by_contra hpX
    have := hng p hp hpX
    rw [Nat.blt_eq] at hlt; omega
  · rw [C.hbad p hp] at hd; exact absurd hd (by simp)
  · exact hfX p ((memB_iff p F).mp hd)

-- Section 6. Upper bound, gap teleportation, and Mersenne tail.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP; have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1; rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem ngap_bounds (Pi S : ℕ) : 1 ≤ ngap Pi S ∧ ngap Pi S ≤ NGAP_CAP := by
  rw [ngap_eq, minNat_eq]
  exact ⟨le_min (Nat.succ_pos _) (by decide), min_le_right _ _⟩

theorem ngap_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hup : upOkA Pi S = false)
    {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : ngap Pi S ≤ q := by
  have hlt : 2188 * S < 4374 * Pi := by
    rw [upOkA_eq] at hup; exact ble_false.mp hup
  have hF : X.toFinset ⊆ P := fun x hx => b.xP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq b.nd, ← b.hS] at h1
  rw [prod_eq b.nd, ← b.hPi] at h2
  have hqS : q ∈ P \ X.toFinset := Finset.mem_sdiff.mpr ⟨hqP, fun h => hqX (List.mem_toFinset.mp h)⟩
  have hrest_le : ∏ p ∈ (P \ X.toFinset).erase q, p ≤ ∏ p ∈ (P \ X.toFinset).erase q, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hq_ineq : (∏ p ∈ P \ X.toFinset, p) * (q + 1) ≤ q * ∏ p ∈ P \ X.toFinset, (p + 1) := by
    rw [← Finset.mul_prod_erase _ _ hqS, ← Finset.mul_prod_erase _ _ hqS]
    calc q * (∏ p ∈ (P \ X.toFinset).erase q, p) * (q + 1)
        = q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, p) := by ring
      _ ≤ q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ = q * ((q + 1) * ∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) := by ring
  have hSpos : 0 < S := by
    rw [b.hS]; unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have hE := C.E
  rw [← h1, ← h2] at hE
  have hgt : 2 ^ m * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) <
      2 ^ m * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := by
    have h1' : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * Pi) =
        2 ^ m * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := by rw [pow_succ]; ring
    have h2' : (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * S) =
        2 ^ m * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) +
          2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) := by ring
    have hpos2 : 0 < 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hSpos) (Finset.prod_pos fun p _ => Nat.succ_pos p)
    rw [h1', h2'] at hE; omega
  have hgt2 : 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) < 4374 * Pi * ∏ p ∈ P \ X.toFinset, p :=
    Nat.lt_of_mul_lt_mul_left hgt
  have hqpos : 0 < q := (C.hP q hqP).1.pos
  have hmul : 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p <
      4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p :=
    calc 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p
        = 2188 * S * ((∏ p ∈ P \ X.toFinset, p) * (q + 1)) := by ring
      _ ≤ 2188 * S * (q * ∏ p ∈ P \ X.toFinset, (p + 1)) := Nat.mul_le_mul_left _ hq_ineq
      _ = q * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) := by ring
      _ < q * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := Nat.mul_lt_mul_of_pos_left hgt2 hqpos
      _ = 4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p := by ring
  have hq_strict : 2188 * S * (q + 1) < 4374 * Pi * q :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hdiv_lt : 2188 * S / (4374 * Pi - 2188 * S) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4374 * Pi - 2188 * S)]
    have hsub : q * (4374 * Pi - 2188 * S) + q * (2188 * S) = q * (4374 * Pi) := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left q (by omega))]
    linarith
  rw [ngap_eq, minNat_eq]
  exact (min_le_left _ _).trans (by omega)

theorem pow2Go_step {n p k e : ℕ} (hp : p = 2 ^ k) (h1 : p ≤ n) (h2 : n < 2 ^ (2 * e) * p) :
    let p' := cond (Nat.ble (p * 2 ^ e) n) (p * 2 ^ e) p
    (∃ k', p' = 2 ^ k') ∧ p' ≤ n ∧ n < 2 ^ e * p' := by
  dsimp only
  cases hb : Nat.ble (p * 2 ^ e) n
  · rw [cond_false]
    have hgt := ble_false.mp hb
    exact ⟨⟨k, hp⟩, h1, by linarith⟩
  · rw [cond_true]
    have hle := Nat.le_of_ble_eq_true hb
    refine ⟨⟨k + e, by rw [hp, pow_add]⟩, hle, ?_⟩
    have e2 : 2 ^ e * (p * 2 ^ e) = 2 ^ (2 * e) * p := by
      rw [show 2 * e = e + e by omega, pow_add]; ring
    rw [e2]; exact h2

theorem pow2Of_spec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 128) :
    (∃ k, pow2Of n = 2 ^ k) ∧ pow2Of n ≤ n ∧ n < 2 * pow2Of n := by
  have step : ∀ (e : ℕ) (rest : List ℕ) (p : ℕ),
      (∃ k, p = 2 ^ k) → p ≤ n → n < 2 ^ (2 * e) * p →
      (∀ p', (∃ k', p' = 2 ^ k') → p' ≤ n → n < 2 ^ e * p' →
        (∃ k, pow2Go n rest p' = 2 ^ k) ∧ pow2Go n rest p' ≤ n ∧ n < 2 * pow2Go n rest p') →
      (∃ k, pow2Go n (2 ^ e :: rest) p = 2 ^ k) ∧ pow2Go n (2 ^ e :: rest) p ≤ n ∧
        n < 2 * pow2Go n (2 ^ e :: rest) p := by
    intro e rest p ⟨k, hk⟩ h1 h2 hnext
    have h0 : pow2Go n (2 ^ e :: rest) p =
        cond (Nat.ble (p * 2 ^ e) n) (pow2Go n rest (p * 2 ^ e)) (pow2Go n rest p) := rfl
    rw [h0]
    have hs := pow2Go_step hk h1 h2
    cases hb : Nat.ble (p * 2 ^ e) n
    · rw [hb, cond_false] at hs; rw [cond_false]; exact hnext p hs.1 hs.2.1 hs.2.2
    · rw [hb, cond_true] at hs; rw [cond_true]; exact hnext (p * 2 ^ e) hs.1 hs.2.1 hs.2.2
  have hbase : ∀ p', (∃ k', p' = 2 ^ k') → p' ≤ n → n < 2 ^ 1 * p' →
      (∃ k, pow2Go n [] p' = 2 ^ k) ∧ pow2Go n [] p' ≤ n ∧ n < 2 * pow2Go n [] p' := by
    intro p' h1 h2 h3; simpa [pow2Go] using ⟨h1, h2, h3⟩
  unfold pow2Of
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have e8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have e4 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e1 : (2 : ℕ) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  exact step 64 _ 1 ⟨0, rfl⟩ hn1 (by simpa using hn2) fun _ h1 h2 h3 =>
    step 32 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
      step 16 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
        step 8 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
          step 4 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
            step 2 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
              step 1 _ _ h1 h2 h3 hbase

theorem fuGo_spec (n : ℕ) : ∀ (k fu : ℕ), 2 * n ≤ 256 ^ (fu + k) → 2 * n ≤ 256 ^ fuGo n k fu (256 ^ fu)
  | 0, fu, h => by simpa [fuGo] using h
  | k + 1, fu, h => by
    have h0 : fuGo n (k + 1) fu (256 ^ fu) =
        cond (Nat.ble (2 * n) (256 ^ fu)) fu (fuGo n k (fu + 1) (256 * 256 ^ fu)) := rfl
    rw [h0]
    cases hb : Nat.ble (2 * n) (256 ^ fu)
    · rw [cond_false, show 256 * 256 ^ fu = 256 ^ (fu + 1) by rw [pow_succ]; ring]
      exact fuGo_spec n k (fu + 1) (by rw [show fu + 1 + k = fu + (k + 1) by omega]; exact h)
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb

theorem fuOf_spec {n : ℕ} (hn : n ≤ NGAP_CAP) : 2 * n ≤ 256 ^ fuOf n := by
  unfold fuOf
  have h : 2 * n ≤ 256 ^ (1 + 16) := by unfold NGAP_CAP at hn; omega
  simpa using fuGo_spec n 16 1 h

-- Mersenne prime tail bound up to 2^89 - 1.

theorem mersenne_dvd {a : ℕ} (ha : 1 ≤ a) : ∀ b : ℕ, 2 ^ a - 1 ∣ 2 ^ (a * b) - 1
  | 0 => by simp
  | b + 1 => by
    have ih := mersenne_dvd ha b
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h12 : 1 ≤ 2 ^ a * 2 ^ (a * b) := Nat.mul_pos h2 h1
    have hsplit : 2 ^ (a * (b + 1)) - 1 = 2 ^ a * (2 ^ (a * b) - 1) + (2 ^ a - 1) := by
      have e : 2 ^ (a * (b + 1)) = 2 ^ a * 2 ^ (a * b) := by rw [mul_add, mul_one, pow_add, mul_comm]
      rw [e]; zify [h1, h2, h12]; ring
    rw [hsplit]
    exact Nat.dvd_add (ih.mul_left _) (dvd_refl _)

theorem mersenne_exp_prime {k : ℕ} (hp : (2 ^ k - 1).Prime) : k.Prime := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> exact absurd hp (by decide)
  by_contra hnp
  set a := k.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := ha_prime.two_le
  have ha_dvd : a ∣ k := Nat.minFac_dvd k
  have ha_lt : a < k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ha_dvd) fun he =>
    hnp (he ▸ ha_prime)
  obtain ⟨b, hb⟩ := ha_dvd
  have hdvd : 2 ^ a - 1 ∣ 2 ^ k - 1 := hb ▸ mersenne_dvd (by omega) b
  have hd1 : 1 < 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha2)
    omega
  have hdlt : 2 ^ a - 1 < 2 ^ k - 1 := by
    have : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) ha_lt
    have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    omega
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

theorem not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

theorem mersenne_lt_89 {k : ℕ} (hp : (2 ^ k - 1).Prime) (hk3 : 3 < k) (hk89 : k < 89) :
    k ∈ ({5, 7, 13, 17, 19, 31, 61} : Finset ℕ) := by
  have hkp := mersenne_exp_prime hp
  interval_cases k
  all_goals first
    | decide
    | exact absurd hkp (by decide)
    | exact absurd hp (not_prime_of_dvd (d := 23) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 47) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 233) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 223) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 13367) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 431) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 2351) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 6361) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 179951) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 193707721) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 228479) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 439) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 2687) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 167) (by decide) (by decide) (by decide))

def MSET : Finset ℕ := {31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951}

theorem one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_le_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (h1 : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hd1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  rw [← Finset.prod_sdiff hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hd1 hs0

theorem mPair_bound {N : ℕ} (hN : 8 ≤ N) {C : Finset ℕ} (hCp : ∀ q ∈ C, q.Prime)
    (hCN : ∀ q ∈ C, N ≤ q) (hCpow : ∀ q ∈ C, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mPair N).1 : ℚ) / ((mPair N).2 : ℚ) ∧ 0 < (mPair N).2 := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not C (fun q => q < 618970019642690137449562111)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsub : C.filter (fun q => q < 618970019642690137449562111) ⊆ MSET.filter (fun p => N ≤ p) := by
    intro q hq
    obtain ⟨hqC, hq89⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hCpow q hqC
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hqN := hCN q hqC
    have hk3 : 3 < k := by
      by_contra hle
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (show k ≤ 3 by omega)
      omega
    have hk89 : k < 89 := by
      by_contra hge
      have h1 : 2 ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (show 89 ≤ k by omega)
      have h2 : (2 ^ 89 : ℕ) = 618970019642690137449562112 := by norm_num
      omega
    have hkm := mersenne_lt_89 (hq_eq ▸ hCp q hqC) hk3 hk89
    refine Finset.mem_filter.mpr ⟨?_, hqN⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
    rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hq_eq]; decide)
  have hlo : ∏ q ∈ C.filter (fun q => q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine prod_le_of_subset_one_le hsub fun p hp => ?_
    have hpM := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℚ) ≤ p := by
      have : 31 ≤ p := by
        simp only [MSET, Finset.mem_insert, Finset.mem_singleton] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact_mod_cast (by omega : 2 ≤ p)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hhi_bound : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    intro M hM4 hM
    refine tail_bound _ _ M rfl hM4 hM fun q hq q' hq' hlt => ?_
    obtain ⟨k, hk⟩ := hCpow q (Finset.mem_filter.mp hq).1
    obtain ⟨k', hk'⟩ := hCpow q' (Finset.mem_filter.mp hq').1
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge); omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hhi0 : 0 ≤ ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hCp q (Finset.mem_filter.mp hq).1).pos
  have hlo0 : 0 ≤ ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hpM := (Finset.mem_filter.mp hp).1
      have : 2 ≤ p := by
        simp only [MSET, Finset.mem_insert, Finset.mem_singleton] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact B_nonneg (by omega)
  have hcomb : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1))) * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    intro M hM4 hM
    rw [← hsplit]
    exact mul_le_mul hlo (hhi_bound M hM4 hM) hhi0 hlo0
  have hhi89 : ∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), 618970019642690137449562111 ≤ q :=
    fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2
  unfold mPair
  cases h524 : Nat.ble N 524287
  · rw [cond_false]
    have hgt524 := ble_false.mp h524
    cases h61 : Nat.ble N 2305843009213693951
    · rw [cond_false]
      have hgt61 := ble_false.mp h61
      have hfil : MSET.filter (fun p => N ≤ p) = ∅ := by
        ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
      cases h89 : Nat.ble N 618970019642690137449562111
      · rw [cond_false]
        have hgt89 := ble_false.mp h89
        refine ⟨?_, by change 0 < N - 3; omega⟩
        have hc := hcomb N (by omega) (fun q hq => hCN q (Finset.mem_filter.mp hq).1)
        rw [hfil, Finset.prod_empty, one_mul] at hc
        change ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ)
        have e : ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ) = ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 3 ≤ N)]; norm_num
        rw [e]; exact hc
      · rw [cond_true]
        refine ⟨?_, by unfold MD7; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil, Finset.prod_empty, one_mul] at hc
        exact hc.trans (by unfold MN7 MD7; norm_num)
    · rw [cond_true]
      have hle61 := Nat.le_of_ble_eq_true h61
      cases h31 : Nat.ble N 2147483647
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | rfl | omega
          · rintro rfl; exact ⟨by decide, hle61⟩
        refine ⟨?_, by unfold MD6; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN6 MD6; norm_num)
      · rw [cond_true]
        have hle31 := Nat.le_of_ble_eq_true h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD5; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN5 MD5; norm_num)
  · rw [cond_true]
    have hle524 := Nat.le_of_ble_eq_true h524
    cases h127 : Nat.ble N 127
    · rw [cond_false]
      have hgt127 := ble_false.mp h127
      cases h8191 : Nat.ble N 8191
      · rw [cond_false]
        have hgt8191 := ble_false.mp h8191
        cases h131 : Nat.ble N 131071
        · rw [cond_false]
          have hgt131 := ble_false.mp h131
          have hfil : MSET.filter (fun p => N ≤ p) = {524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD4; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN4 MD4; norm_num)
        · rw [cond_true]
          have hle131 := Nat.le_of_ble_eq_true h131
          have hfil : MSET.filter (fun p => N ≤ p) = {131071, 524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD3; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN3 MD3; norm_num)
      · rw [cond_true]
        have hle8191 := Nat.le_of_ble_eq_true h8191
        have hfil : MSET.filter (fun p => N ≤ p) = {8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD2; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN2 MD2; norm_num)
    · rw [cond_true]
      have hle127 := Nat.le_of_ble_eq_true h127
      cases h31 : Nat.ble N 31
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD1; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN1 MD1; norm_num)
      · rw [cond_true]
        have hle31 := Nat.le_of_ble_eq_true h31
        have hfil : MSET.filter (fun p => N ≤ p) = MSET := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD0; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MSET MN0 MD0; norm_num)

-- Section 7. Lower bounds: Fast, Mod3, and Gcd3+Sharp.

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E; push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

theorem base_ratio_eq {S Pi mn md : ℕ} (hPi : 0 < Pi) (hmd : 0 < md) :
    (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) =
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) / 2 := by
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp

theorem contra_from_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi mn md : ℕ} (b : Base P X N PN fu F OQ S Pi) (hmd : 0 < md)
    {B : ℚ} (hQle : ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ((mn : ℚ) / md) * B)
    (_hB0 : 0 ≤ B)
    (hlt : (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) * B < 1) :
    False := by
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
  have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (S : ℚ) / Pi := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (S : ℚ) / Pi * (((mn : ℚ) / md) * B) := mul_le_mul_of_nonneg_left hQle hSq
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) * B := by
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi * (((mn : ℚ) / md) * B)) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  rw [base_ratio_eq hPipos hmd] at hlt
  linarith

theorem lowOkFast_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hL8 : 8 ≤ L)
    (hnum : (2 ^ 256 + 1) * 2188 * S * (mPair L).1 * (L + 1) ^ (OQ.length + ledgerLeftA S) <
      2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 * (L - 1) ^ (OQ.length + ledgerLeftA S)) : False := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQL : ∀ q ∈ P.filter (fun p => p ∉ X), L ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hβL : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQL q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hBL1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq; obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * S := fun hd => by
    rw [b.hS] at hd
    have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 := prod_mul_dvd b.xP b.nd (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
      (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
    have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeftA S :=
    ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  obtain ⟨hprodC, hmd⟩ := mPair_bound hL8
    (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1)
    (fun q hq => hQL q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)) hpow
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβL q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1) (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB0 : (0 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := le_trans zero_le_one hBL1
  have hpowle : (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (OQ.length + ledgerLeftA S) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hBL1 (Nat.add_le_add hcardA hcardB)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((mPair L).1 : ℚ) / ((mPair L).2 : ℚ)) * (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (OQ.length + ledgerLeftA S) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc, mul_comm (((mPair L).1 : ℚ) / _)]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_ (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  refine contra_from_bound C b hmd (hpath.trans hRbound) (pow_nonneg hB0 _) ?_
  have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos (fun x hx => (C.hP x (b.xP x hx)).1.pos)
  have hLm1 : (0 : ℚ) < (L : ℚ) - 1 := by linarith
  have hden_pos : (0 : ℚ) < (((2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 : ℕ) : ℚ)) * ((L : ℚ) - 1) ^ (OQ.length + ledgerLeftA S) :=
    mul_pos (by exact_mod_cast (show 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 by positivity)) (pow_pos hLm1 _)
  rw [div_pow, div_mul_div_comm, div_lt_one hden_pos]
  have hq := (Nat.cast_lt (α := ℚ)).mpr hnum
  have hLsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hLadd : ((L + 1 : ℕ) : ℚ) = (L : ℚ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_mul (m := (2 ^ 256 + 1) * 2188 * S * (mPair L).1),
      Nat.cast_mul (m := 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2),
      Nat.cast_pow, Nat.cast_pow, hLadd, hLsub] at hq
  exact hq

theorem lowOkFast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hchk : lowOkFast OQ S Pi L = true) : False := by
  rw [lowOkFast_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  exact lowOkFast_kill C b hcl hchk.1 hchk.2

-- Ordered-parent and β_sharp infrastructure (when ledgerLeftA S = 0).

noncomputable def β_sharp (q : ℕ) : ℚ :=
  if smallComp (2 * q - 1) = true ∧ 8 ≤ q then
    (4 * ((q : ℚ) + 1)) / (4 * (q : ℚ) - 1)
  else
    ((q : ℚ) + 1) / ((q : ℚ) - 1)

theorem β_sharp_le_B {q : ℕ} (_hq : 2 ≤ q) : β_sharp q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact le_refl _

theorem β_sharp_nonneg {q : ℕ} (hq : 1 ≤ q) : 0 ≤ β_sharp q := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    exact div_nonneg (by linarith) (by linarith)
  · exact B_nonneg (by omega)

theorem one_add_le_β_sharp {q : ℕ} (hq : 2 ≤ q) : 1 + 1 / (q : ℚ) ≤ β_sharp q := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    have e : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / (q : ℚ) := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact one_add_le_B hq

theorem β_sharp_step {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpno3 : ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqno3 : ¬ 3 ∣ q + 1) (hdvd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * β_sharp p ≤ β_sharp q := by
  have h2q := two_mul_le hq hq2 hp hp2 hdvd
  have hble := β_sharp_le_B hp.two_le
  have h1q0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
  have hstepB : (1 + 1 / (q : ℚ)) * β_sharp p ≤ (1 + 1 / (q : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    mul_le_mul_of_nonneg_left hble h1q0
  conv_rhs => unfold β_sharp
  split_ifs with h
  · obtain ⟨hsc, hq8⟩ := h
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have h2dvd : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
    have h2q_dvd : 2 * q ∣ p + 1 :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)).mul_dvd_of_dvd_of_dvd h2dvd hdvd
    obtain ⟨k, hk⟩ := h2q_dvd
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hqmod : q % 3 = 1 := by
        have h3nd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
        omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · omega
      · have heq : p = 2 * q - 1 := by omega
        rw [← heq, not_smallComp hp] at hsc; exact absurd hsc (by simp)
      · have h3p : 3 ∣ p := by omega
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
      · exact hpno3 ⟨2 * q, by omega⟩
    have h8q : 8 * q - 1 ≤ p := by
      have : 2 * q * 4 ≤ 2 * q * k := Nat.mul_le_mul_left _ hk4
      omega
    have hB8 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) h8q
    have hqq : (8 : ℚ) ≤ q := by exact_mod_cast hq8
    have he8 : (1 + 1 / (q : ℚ)) * ((((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1)) =
        4 * ((q : ℚ) + 1) / (4 * (q : ℚ) - 1) := by
      have hsub : ((8 * q - 1 : ℕ) : ℚ) = 8 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub, show (8 * (q : ℚ) - 1) - 1 = 2 * (4 * (q : ℚ) - 1) by ring,
          show (8 * (q : ℚ) - 1) + 1 = 8 * (q : ℚ) by ring]
      field_simp; ring
    exact hstepB.trans ((mul_le_mul_of_nonneg_left hB8 h1q0).trans (le_of_eq he8))
  · exact hstepB.trans (B_step hq.two_le h2q)

theorem sharp_of_ge_two_mul {q l0 : ℕ} (hl0 : 8 ≤ l0) (hq : 2 * l0 ≤ q) :
    β_sharp q ≤ 4 * ((l0 : ℚ) + 1) / (4 * (l0 : ℚ) - 1) := by
  have h1 : β_sharp q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := β_sharp_le_B (by omega)
  have h2 : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (((2 * l0 : ℕ) : ℚ) + 1) / (((2 * l0 : ℕ) : ℚ) - 1) :=
    B_anti (by omega) hq
  have hlq : (8 : ℚ) ≤ l0 := by exact_mod_cast hl0
  have h3 : (((2 * l0 : ℕ) : ℚ) + 1) / (((2 * l0 : ℕ) : ℚ) - 1) ≤ 4 * ((l0 : ℚ) + 1) / (4 * (l0 : ℚ) - 1) := by
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact h1.trans (h2.trans h3)

theorem liftQ_spec {N PN q pq a : ℕ} (hPN : ∃ m, PN = 2 ^ m) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hpq : ∃ k, pq = 2 ^ k) (hpq1 : pq ≤ q) (hpq2 : q < 2 * pq) (ha : 1 ≤ a) (hgt : N < 2 ^ a * q) :
    (∃ b, 1 ≤ b ∧ liftQ N PN q pq = 2 ^ b * q) ∧ N < liftQ N PN q pq ∧ liftQ N PN q pq ≤ 2 ^ a * q := by
  rw [liftQ_eq]
  cases h2q : Nat.blt N (2 * q)
  · rw [cond_false, liftQAux_eq]
    have h2qle : 2 * q ≤ N := blt_false.mp h2q
    obtain ⟨m, rfl⟩ := hPN; obtain ⟨k, rfl⟩ := hpq
    have hkm : k < m := by
      by_contra hge
      have : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
      omega
    obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
    have hdiv : 2 ^ (k + (d + 1)) / 2 ^ k = 2 ^ (d + 1) := by
      rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hdiv]
    cases hv1 : Nat.blt N (2 ^ (d + 1) * q)
    · rw [cond_false]
      have hv1le : 2 ^ (d + 1) * q ≤ N := blt_false.mp hv1
      have hgt2 : N < 2 * (2 ^ (d + 1) * q) := by
        have h1 : 2 ^ (k + (d + 1)) * 2 = 2 * (2 ^ (d + 1) * 2 ^ k) := by rw [pow_add]; ring
        have h2 : 2 * (2 ^ (d + 1) * 2 ^ k) ≤ 2 * (2 ^ (d + 1) * q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpq1)
        omega
      have ha2 : d + 2 ≤ a := by
        by_contra hlt
        have : 2 ^ a ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (show a ≤ d + 1 by omega)
        have : 2 ^ a * q ≤ 2 ^ (d + 1) * q := Nat.mul_le_mul_right q this
        omega
      have heq : 2 * (2 ^ (d + 1) * q) = 2 ^ (d + 2) * q := by rw [pow_succ]; ring
      refine ⟨⟨d + 2, by omega, heq⟩, hgt2, ?_⟩
      rw [heq]; exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) ha2)
    · rw [cond_true]
      have hv1gt : N < 2 ^ (d + 1) * q := Nat.blt_eq.mp hv1
      have ha1 : d + 1 ≤ a := by
        by_contra hlt
        have h1 : 2 ^ a ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (show a ≤ d by omega)
        have h2 : 2 ^ a * q < 2 ^ d * (2 * 2 ^ k) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right q h1) (Nat.mul_lt_mul_of_pos_left hpq2 (by positivity))
        have e : 2 ^ d * (2 * 2 ^ k) = 2 ^ (k + (d + 1)) := by rw [pow_add, pow_succ]; ring
        rw [e] at h2; omega
      exact ⟨⟨d + 1, by omega, rfl⟩, hv1gt, Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) ha1)⟩
  · rw [cond_true]
    have h2qgt : N < 2 * q := Nat.blt_eq.mp h2q
    refine ⟨⟨1, le_refl 1, by ring⟩, h2qgt, ?_⟩
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact Nat.mul_le_mul_right q (by omega)

theorem mod3Pair_spec {Ljoint v : ℕ} (hv : 4 ≤ v) (hLj : Ljoint = 0 ∨ 4 ≤ Ljoint) :
    0 < (mod3Pair Ljoint v).2 ∧
    (1 : ℚ) ≤ ((mod3Pair Ljoint v).1 : ℚ) / ((mod3Pair Ljoint v).2 : ℚ) ∧
    (∀ q : ℕ, q.Prime → q ≠ 3 →
      ((∃ k, q + 1 = 2 ^ k * v) ∨ (Ljoint ≠ 0 ∧ Ljoint ≤ q)) →
      β_sharp q ≤ ((mod3Pair Ljoint v).1 : ℚ) / ((mod3Pair Ljoint v).2 : ℚ)) := by
  rw [mod3Pair_eq]
  have hB : ∀ L : ℕ, 3 ≤ L → 0 < L - 1 ∧ (1 : ℚ) ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) ∧
      (∀ q : ℕ, L ≤ q → β_sharp q ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ)) := by
    intro L hL
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [Nat.cast_succ, hsub]
      exact (β_sharp_le_B (by omega)).trans (B_anti (by omega) hq)
  cases hm3 : Nat.beq ((v - 1) % 3) 0
  · rw [cond_false]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hL := hB (v - 1) (by omega)
      have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨hn0, hle⟩
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := Nat.le_mul_of_pos_left _ h2k
        omega
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨_, hle⟩
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := Nat.le_mul_of_pos_left _ h2k
        omega
      · exact hle
  · rw [cond_true]
    have hv03 : 3 ∣ v - 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm3)
    have hsolo_ge : ∀ q : ℕ, q.Prime → q ≠ 3 → (∃ k, q + 1 = 2 ^ k * v) → 2 * v - 1 ≤ q := by
      intro q hqp hq3 ⟨k, hk⟩
      rcases k with _ | k
      · rw [pow_zero, one_mul] at hk
        have hqeq : q = v - 1 := by omega
        exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (hqeq ▸ hv03)).symm hq3
      · have h2k : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (show 1 ≤ k + 1 by omega)
        have : 2 * v ≤ 2 ^ (k + 1) * v := Nat.mul_le_mul_right _ (by omega)
        omega
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1))
    · rw [cond_false]
      have hL := hB (2 * v - 1) (by omega)
      have ep : (2 * v, 2 * v - 2) = ((2 * v - 1) + 1, (2 * v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨hn0, hle⟩
      · exact hsolo_ge q hqp hq3 hs
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨_, hle⟩
      · exact hb.2.trans (hsolo_ge q hqp hq3 hs)
      · exact hle

theorem badSolo_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : badSolo F q = false := by
  unfold badSolo
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
  refine ⟨?_, C.hbad q hqP, ?_, not_smallComp (C.hP q hqP).1⟩
  · rw [beq_false_iff]
    intro h0
    have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.hP q hqP).1).mp h3
    exact C.hz (this ▸ hqP)
  · cases hb : memB q F
    · rfl
    · exact absurd (hfX q ((memB_iff q F).mp hb)) hqX

theorem gcd3Pair_spec {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) (Ljoint : ℕ) (hLj : Ljoint = 0 ∨ 4 ≤ Ljoint) :
    ∀ (k v : ℕ), 4 ≤ v →
    0 < (gcd3Pair F Ljoint k v).2 ∧
    (1 : ℚ) ≤ ((gcd3Pair F Ljoint k v).1 : ℚ) / ((gcd3Pair F Ljoint k v).2 : ℚ) ∧
    (∀ q : ℕ, q ∈ P → q ∉ X →
      ((∃ a, q + 1 = 2 ^ a * v) ∨ (Ljoint ≠ 0 ∧ Ljoint ≤ q)) →
      β_sharp q ≤ ((gcd3Pair F Ljoint k v).1 : ℚ) / ((gcd3Pair F Ljoint k v).2 : ℚ)) := by
  have hB : ∀ L : ℕ, 3 ≤ L → 0 < L - 1 ∧ (1 : ℚ) ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) ∧
      (∀ q : ℕ, L ≤ q → β_sharp q ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ)) := by
    intro L hL
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [Nat.cast_succ, hsub]
      exact (β_sharp_le_B (by omega)).trans (B_anti (by omega) hq)
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [gcd3Pair_zero]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hL := hB (v - 1) (by omega)
      have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · exact hle
  | succ k ih =>
    intro v hv
    rw [gcd3Pair_succ]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hLj_gt : Ljoint ≠ 0 → v - 1 < Ljoint := by
        intro hn0
        rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        exact ble_false.mp (hb.resolve_left hn0)
      cases hbs : badSolo F (v - 1)
      · rw [cond_false]
        cases hsh : (Nat.ble 8 (v - 1) && ((Nat.beq Ljoint 0 || Nat.ble (2 * (v - 1)) Ljoint) && smallComp (2 * (v - 1) - 1)))
        · rw [cond_false]
          have hL := hB (v - 1) (by omega)
          have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
          rw [ep]
          refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
          rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
          · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
            omega
          · have := hLj_gt hn0; omega
        · rw [cond_true]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hsh
          obtain ⟨hv8, hLj2, hsc⟩ := hsh
          set v0 := v - 1
          have hv_eq : v = v0 + 1 := by omega
          have hvq : (8 : ℚ) ≤ v0 := by exact_mod_cast hv8
          have he : ((4 * v : ℕ) : ℚ) / ((4 * v0 - 1 : ℕ) : ℚ) =
              4 * ((v0 : ℚ) + 1) / (4 * (v0 : ℚ) - 1) := by
            rw [hv_eq, Nat.cast_sub (by omega)]; push_cast; ring
          refine ⟨by omega, ?_, fun q _ _ hq => ?_⟩
          · rw [he, le_div_iff₀ (by linarith)]; linarith
          · rw [he]
            rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
            · rcases a with _ | a
              · rw [pow_zero, one_mul] at ha
                have hqv : q = v0 := by omega
                rw [hqv]; unfold β_sharp; rw [if_pos ⟨hsc, hv8⟩]
              · have h2a : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (show 1 ≤ a + 1 by omega)
                have : 2 * v ≤ 2 ^ (a + 1) * v := Nat.mul_le_mul_right _ (by omega)
                exact sharp_of_ge_two_mul hv8 (by omega)
            · have h2le : 2 * v0 ≤ Ljoint := hLj2.resolve_left hn0
              exact sharp_of_ge_two_mul hv8 (h2le.trans hle)
      · rw [cond_true]
        have ih' := ih (2 * v) (by omega)
        refine ⟨ih'.1, ih'.2.1, fun q hqP hqX hq => ih'.2.2 q hqP hqX ?_⟩
        rcases hq with ⟨a, ha⟩ | hJ
        · left
          rcases a with _ | a
          · rw [pow_zero, one_mul] at ha
            have hqv : q = v - 1 := by omega
            rw [← hqv, badSolo_false C hfX hqP hqX] at hbs
            exact absurd hbs (by simp)
          · exact ⟨a, by rw [ha, pow_succ]; ring⟩
        · exact Or.inr hJ
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · exact hle

-- Unified ordered-parent setup when ledgerLeftA S = 0.

theorem led0_setup {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hled0 : ledgerLeftA S = 0) :
    ∃ (g : ℕ → ℕ) (R : Finset ℕ),
      ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, β_sharp q ∧
      (∀ q ∈ R, q ∈ P ∧ q ∉ X ∧ N ≤ q) ∧
      (∀ q ∈ R, g q = 1 → ∃ k, q + 1 = 2 ^ k) ∧
      (∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst) ∧
      (∀ q ∈ R, ∀ q' ∈ R, g q ≠ 1 → g q = g q' → q = q') ∧
      (∀ q ∈ R, ∀ e ∈ OQ, g q = e.1 →
        (∃ a, 1 ≤ a ∧ q + 1 = 2 ^ a * e.1) ∨
        (∃ e' ∈ OQ, e.1 < e'.1 ∧ 2 * e.1 * e'.1 - 1 ≤ q)) := by
  classical
  set Q := P.filter (fun p => p ∉ X)
  have hQP : ∀ q ∈ Q, q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ Q, q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ Q, N ≤ q := fun q hq => by by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hno3 : ∀ q ∈ Q, ¬ 3 ∣ q + 1 := fun q hq h3 => by
    have h1 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr (hQP q hq))
      (fun r hr => (Finset.mem_singleton.mp hr) ▸ hQX q hq)
    rw [Finset.prod_singleton, ← b.hS] at h1
    have h2 : ¬ 3 ^ 7 ∣ 3 ^ 1 * S := fun hd => by
      have h3' : 3 ^ 1 * S ∣ (q + 1) * S := Nat.mul_dvd_mul_right (by simpa using h3) S
      exact C.led (hd.trans (h3'.trans h1))
    have := ledger_spec h2
    omega
  let SQ : ℕ → Finset ℕ := fun q => (q + 1).primeFactors.filter (fun c => c ≠ 2 ∧ c ≠ 3 ∧ c ∉ X)
  let SX : ℕ → Finset ℕ := fun q => (q + 1).primeFactors.filter (fun c => c ≠ 2 ∧ c ≠ 3 ∧ c ∈ X)
  let g : ℕ → ℕ := fun q =>
    if h : (SQ q).Nonempty then (SQ q).min' h
    else if h' : (SX q).Nonempty then (SX q).min' h'
    else 1
  have hgdvd : ∀ q ∈ Q, g q ≠ 1 → (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 3 ∧ g q ∣ q + 1 ∧ g q ∈ P ∧ 2 * g q ≤ q + 1 := by
    intro q hq hg1
    have hmem : g q ∈ (q + 1).primeFactors ∧ g q ≠ 2 ∧ g q ≠ 3 := by
      dsimp only [g] at hg1 ⊢
      split_ifs at hg1 ⊢ with h1 h2
      · have hm := Finset.mem_filter.mp (Finset.min'_mem (SQ q) h1); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · have hm := Finset.mem_filter.mp (Finset.min'_mem (SX q) h2); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · exact absurd rfl hg1
    have hc := Nat.prime_of_mem_primeFactors hmem.1
    have hcd := Nat.dvd_of_mem_primeFactors hmem.1
    have hcP := C.s1 _ hc hmem.2.1 hmem.2.2 q (hQP q hq) hcd
    exact ⟨hc, hmem.2.1, hmem.2.2, hcd, hcP, two_mul_le hc hmem.2.1 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 hcd⟩
  have hgQ1 : ∀ q ∈ Q, g q ∈ Q → g q ≠ 1 := fun q _ hgq h1 => by
    have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β_sharp Q.card Q rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, -, h2⟩ := hgdvd q hq (hgQ1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q hq (hgQ1 q hq hgq)
      obtain ⟨-, -, -, hd', -, -⟩ := hgdvd q' hq' (he ▸ hgQ1 q hq hgq)
      exact C.s3 _ hc hc2 hc3 q (hQP q hq) q' (hQP q' hq') hd (he ▸ hd'))
    (fun q hq => one_add_le_β_sharp (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q hq (hgQ1 q hq hgq)
      exact β_sharp_step (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (fun e => C.hz (e ▸ hQP q hq)) (hno3 q hq)
        hc hc2 hc3 (hno3 _ hgq) hd)
  set R := Q.filter (fun q => g q ∉ Q)
  have hRQ : ∀ q ∈ R, q ∈ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ Q := fun q hq => (Finset.mem_filter.mp hq).2
  have hSQ_empty : ∀ q ∈ R, ¬ (SQ q).Nonempty := fun q hq hne => by
    have hgq : g q = (SQ q).min' hne := by dsimp only [g]; rw [dif_pos hne]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (SQ q) hne)
    have hc := Nat.prime_of_mem_primeFactors hm.1
    have hcd := Nat.dvd_of_mem_primeFactors hm.1
    have hcP := C.s1 _ hc hm.2.1 hm.2.2.1 q (hQP q (hRQ q hq)) hcd
    exact hRg q hq (hgq ▸ Finset.mem_filter.mpr ⟨hcP, hm.2.2.2⟩)
  refine ⟨g, R, hpath, fun q hq => ⟨hQP q (hRQ q hq), hQX q (hRQ q hq), hQN q (hRQ q hq)⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq hg1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    by_cases hc3 : c = 3
    · exact hno3 q (hRQ q hq) (hc3 ▸ hcd)
    · have hpf : c ∈ (q + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcd, by omega⟩
      by_cases hcX : c ∈ X
      · have hne : (SX q).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2, hc3, hcX⟩⟩
        have hgq : g q = (SX q).min' hne := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hne]
        have hm := Finset.mem_filter.mp (Finset.min'_mem (SX q) hne)
        have hcp := Nat.prime_of_mem_primeFactors hm.1
        rw [hgq] at hg1; rw [hg1] at hcp; exact Nat.not_prime_one hcp
      · exact hSQ_empty q hq ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2, hc3, hcX⟩⟩
  · intro q hq hg1
    obtain ⟨hc, hc2, hc3, hcd, hcP, -⟩ := hgdvd q (hRQ q hq) hg1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q (hQP q (hRQ q hq)) (e ▸ hcd)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) x (b.xP x hx) hcd hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  · intro q hq q' hq' hg1 he
    obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q (hRQ q hq) hg1
    obtain ⟨-, -, -, hd', -, -⟩ := hgdvd q' (hRQ q' hq') (he ▸ hg1)
    exact C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) q' (hQP q' (hRQ q' hq')) hd (he ▸ hd')
  · intro q hq e he hge
    have hg1 : g q ≠ 1 := by
      have hp := (C.hP _ (b.xP _ (b.oq e he).1)).1
      rw [hge]; exact hp.ne_one
    obtain ⟨hc, hc2, hc3, hcd, -, -⟩ := hgdvd q (hRQ q hq) hg1
    have hSXne : (SX q).Nonempty := by
      by_contra hempty
      have : g q = 1 := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_neg hempty]
      exact hg1 this
    have hgq_min : g q = (SX q).min' hSXne := by
      dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hSXne]
    by_cases hother : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ e.1 ∧ c ∣ q + 1
    · right
      obtain ⟨c, hcp, hc2', hc3', hce, hcd'⟩ := hother
      have hpf : c ∈ (q + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hcp, hcd', by omega⟩
      have hcX : c ∈ X := by
        by_contra hcX
        exact hSQ_empty q hq ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2', hc3', hcX⟩⟩
      have hcSX : c ∈ SX q := Finset.mem_filter.mpr ⟨hpf, hc2', hc3', hcX⟩
      have he_le_c : e.1 ≤ c := by rw [← hge, hgq_min]; exact Finset.min'_le (SX q) c hcSX
      have he_lt_c : e.1 < c := lt_of_le_of_ne he_le_c (Ne.symm hce)
      have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun heq => C.hc547 q (hQP q (hRQ q hq)) (heq ▸ hcd')),
        fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hcp hc2' hc3' q (hQP q (hRQ q hq)) x (b.xP x hx) hcd' hcx) ▸ hx)⟩
      obtain ⟨e', he', he'c⟩ := b.op c hop
      refine ⟨e', he', he'c ▸ he_lt_c, ?_⟩
      have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
      have h2dvd : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      have hcop1 : Nat.Coprime 2 e.1 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ((hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)))
      have h2e : 2 * e.1 ∣ q + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2dvd he_dvd
      have hcop2 : Nat.Coprime (2 * e.1) c := Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_two hcp).mpr (Ne.symm hc2'))
        ((Nat.coprime_primes (hge ▸ hc) hcp).mpr (Ne.symm hce))
      have h2ec : 2 * e.1 * c ∣ q + 1 := hcop2.mul_dvd_of_dvd_of_dvd h2e hcd'
      have hle : 2 * e.1 * c ≤ q + 1 := Nat.le_of_dvd (by omega) h2ec
      rw [he'c]; omega
    · left
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      obtain ⟨u, hu⟩ := he_dvd
      have hpow : ∃ a, u = 2 ^ a := by
        refine two_pow_of_no_odd_prime fun c hcp hc2' hcu => ?_
        have hcd' : c ∣ q + 1 := hu ▸ hcu.mul_left e.1
        by_cases hc3' : c = 3
        · exact hno3 q (hRQ q hq) (hc3' ▸ hcd')
        · have hce : c = e.1 := by
            by_contra hne; exact hother ⟨c, hcp, hc2', hc3', hne, hcd'⟩
          have hsq : e.1 * e.1 ∣ q + 1 := by rw [hu]; exact Nat.mul_dvd_mul_left e.1 (hce ▸ hcu)
          exact C.s6 e.1 (hge ▸ hc) (hge ▸ hc2) (hge ▸ hc3) q (hQP q (hRQ q hq)) hsq
      obtain ⟨a, ha⟩ := hpow
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero] at ha
        have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
        have heodd : e.1 % 2 = 1 := (hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)
        rw [ha, mul_one] at hu; omega
      exact ⟨a, ha1, by rw [hu, ha, mul_comm]⟩

-- Connect loop Bool check to rational product inequality.

def mod3Step (N PN : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | [(q, pq)] => mod3Pair 0 (liftQ N PN q pq)
  | (q, pq) :: (q2, _) :: _ =>
    cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq))

def gcd3Step (N PN : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | [(q, pq)] => gcd3Pair F 0 3 (liftQ N PN q pq)
  | (q, pq) :: (q2, _) :: _ =>
    cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq))

def stepProd (step : List (ℕ × ℕ) → ℕ × ℕ) : List (ℕ × ℕ) → ℚ
  | [] => 1
  | e :: rest => (((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ)) * stepProd step rest

theorem lowMod3Loop_lt (N PN : ℕ) : ∀ (T : List (ℕ × ℕ)) (num den : ℕ), 0 < den →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest).Sublist T → 0 < (mod3Step N PN (e :: rest)).2) →
    lowMod3Loop N PN T num den = true →
    ((num : ℚ) / (den : ℚ)) * stepProd (mod3Step N PN) T < 1
  | [], num, den, hden, _, h => by
    have h0 : lowMod3Loop N PN [] num den = Nat.blt num den := rfl
    rw [h0] at h; rw [stepProd, mul_one, div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast Nat.blt_eq.mp h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN [(q, pq)] num den =
        Nat.blt (num * (mod3Pair 0 (liftQ N PN q pq)).1) (den * (mod3Pair 0 (liftQ N PN q pq)).2) := by
      unfold lowMod3Loop; rcases mod3Pair 0 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (mod3Pair 0 (liftQ N PN q pq)).2 := hpos (q, pq) [] (List.Sublist.refl _)
    have hlt := Nat.blt_eq.mp h
    have hsp : stepProd (mod3Step N PN) [(q, pq)] =
        ((mod3Pair 0 (liftQ N PN q pq)).1 : ℚ) / ((mod3Pair 0 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, mod3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast Nat.mul_pos hden hfd)]
    exact_mod_cast hlt
  | (q, pq) :: (q2, pq2) :: rest, num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN ((q, pq) :: (q2, pq2) :: rest) num den =
        cond (Nat.ble (2 * (q * q2) - 1) N)
          (lowMod3Loop N PN ((q2, pq2) :: rest) (num * (N + 1)) (den * (N - 1)))
          (lowMod3Loop N PN ((q2, pq2) :: rest) (num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1)
            (den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2)) := by
      conv_lhs => unfold lowMod3Loop
      change cond (Nat.ble (2 * (q * q2) - 1) N) _ _ = _
      cases Nat.ble (2 * (q * q2) - 1) N
      · rw [cond_false, cond_false]; rcases mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
      · rfl
    rw [h0] at h
    have hstep_pos : 0 < (mod3Step N PN ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (List.Sublist.refl _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (mod3Step N PN (e :: r)).2 := fun e r hs => hpos e r (List.Sublist.cons _ hs)
    have hstep_def : mod3Step N PN ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℚ) /
            ((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((N + 1 : ℕ) : ℚ) / ((N - 1 : ℕ) : ℚ)) * stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (N + 1) : ℕ) : ℚ) / ((den * (N - 1) : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih

theorem lowGcd3Loop_lt (N PN : ℕ) (F : List ℕ) : ∀ (T : List (ℕ × ℕ)) (num den : ℕ), 0 < den →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest).Sublist T → 0 < (gcd3Step N PN F (e :: rest)).2) →
    lowGcd3Loop N PN F T num den = true →
    ((num : ℚ) / (den : ℚ)) * stepProd (gcd3Step N PN F) T < 1
  | [], num, den, hden, _, h => by
    have h0 : lowGcd3Loop N PN F [] num den = Nat.blt num den := rfl
    rw [h0] at h; rw [stepProd, mul_one, div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast Nat.blt_eq.mp h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F [(q, pq)] num den =
        Nat.blt (num * (gcd3Pair F 0 3 (liftQ N PN q pq)).1) (den * (gcd3Pair F 0 3 (liftQ N PN q pq)).2) := by
      unfold lowGcd3Loop; rcases gcd3Pair F 0 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (gcd3Pair F 0 3 (liftQ N PN q pq)).2 := hpos (q, pq) [] (List.Sublist.refl _)
    have hlt := Nat.blt_eq.mp h
    have hsp : stepProd (gcd3Step N PN F) [(q, pq)] =
        ((gcd3Pair F 0 3 (liftQ N PN q pq)).1 : ℚ) / ((gcd3Pair F 0 3 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, gcd3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast Nat.mul_pos hden hfd)]
    exact_mod_cast hlt
  | (q, pq) :: (q2, pq2) :: rest, num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F ((q, pq) :: (q2, pq2) :: rest) num den =
        cond (Nat.ble (2 * (q * q2) - 1) N)
          (lowGcd3Loop N PN F ((q2, pq2) :: rest) (num * (N + 1)) (den * (N - 1)))
          (lowGcd3Loop N PN F ((q2, pq2) :: rest) (num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1)
            (den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2)) := by
      conv_lhs => unfold lowGcd3Loop
      change cond (Nat.ble (2 * (q * q2) - 1) N) _ _ = _
      cases Nat.ble (2 * (q * q2) - 1) N
      · rw [cond_false, cond_false]; rcases gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
      · rfl
    rw [h0] at h
    have hstep_pos : 0 < (gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (List.Sublist.refl _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (gcd3Step N PN F (e :: r)).2 := fun e r hs => hpos e r (List.Sublist.cons _ hs)
    have hstep_def : gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℚ) /
            ((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((N + 1 : ℕ) : ℚ) / ((N - 1 : ℕ) : ℚ)) * stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (N + 1) : ℕ) : ℚ) / ((den * (N - 1) : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih

theorem suffix_mem_gt : ∀ {T : List (ℕ × ℕ)}, T.Pairwise (fun a b => a.1 < b.1) →
    ∀ {e : ℕ × ℕ} {rest : List (ℕ × ℕ)}, (e :: rest) <:+ T →
    ∀ e' ∈ T, e.1 < e'.1 → e' ∈ rest := by
  intro T
  induction T with
  | nil => intro _ _ _ hs; exact absurd (List.IsSuffix.length_le hs) (by simp)
  | cons a t ih =>
    intro hsort e rest hs e' he' hlt
    rw [List.pairwise_cons] at hsort
    rcases List.suffix_cons_iff.mp hs with heq | hs'
    · injection heq with h1 h2; subst h1; subst h2
      rcases List.mem_cons.mp he' with rfl | he'
      · omega
      · exact he'
    · rcases List.mem_cons.mp he' with rfl | he'
      · have hem : e ∈ t := hs'.subset List.mem_cons_self
        have := hsort.1 e hem; omega
      · exact ih hsort.2 hs' e' he' hlt

theorem list_prod_bound_suffix {R : Finset ℕ} {g : ℕ → ℕ}
    (hinj : ∀ q ∈ R, ∀ q' ∈ R, g q ≠ 1 → g q = g q' → q = q')
    (hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q)
    (step : List (ℕ × ℕ) → ℕ × ℕ) :
    ∀ (T : List (ℕ × ℕ)), T.Pairwise (fun a b => a.1 < b.1) →
    (∀ e ∈ T, e.1 ≠ 1) →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ T →
      0 < (step (e :: rest)).2 ∧
      (1 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) ∧
      (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ))) →
    ∏ q ∈ R.filter (fun q => g q ∈ T.map Prod.fst), β_sharp q ≤ stepProd step T ∧
    0 ≤ stepProd step T := by
  intro T
  induction T with
  | nil => intro _ _ _; simp [stepProd]
  | cons e rest ih =>
    intro hsort hne1 hstep
    rw [List.pairwise_cons] at hsort
    have hs := hstep e rest (List.suffix_refl _)
    have hnotmem : e.1 ∉ rest.map Prod.fst := by
      intro hm; obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
      have := hsort.1 b hb; omega
    have hpart : R.filter (fun q => g q ∈ (e :: rest).map Prod.fst) =
        R.filter (fun q => g q = e.1) ∪ R.filter (fun q => g q ∈ rest.map Prod.fst) := by
      ext q; simp only [List.map_cons, List.mem_cons, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint (R.filter (fun q => g q = e.1)) (R.filter (fun q => g q ∈ rest.map Prod.fst)) := by
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      exact hnotmem ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.prod_union hdisj, stepProd]
    have hhead : ∏ q ∈ R.filter (fun q => g q = e.1), β_sharp q ≤
        ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := by
      by_cases hne : (R.filter (fun q => g q = e.1)).Nonempty
      · obtain ⟨q, hq⟩ := hne
        have hsing : R.filter (fun q => g q = e.1) = {q} := by
          ext q'; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨hq'R, hq'g⟩
            have ⟨hqR, hqg⟩ := Finset.mem_filter.mp hq
            exact hinj q' hq'R q hqR (hq'g ▸ hne1 e List.mem_cons_self) (hq'g.trans hqg.symm)
          · rintro rfl; exact Finset.mem_filter.mp hq
        rw [hsing, Finset.prod_singleton]
        exact hs.2.2 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
        exact hs.2.1
    obtain ⟨htail, htail_nn⟩ := ih hsort.2 (fun x hx => hne1 x (List.mem_cons_of_mem _ hx))
      (fun x r hsuf => hstep x r (hsuf.trans (List.suffix_cons e rest)))
    have htail0 : 0 ≤ ∏ q ∈ R.filter (fun q => g q ∈ rest.map Prod.fst), β_sharp q :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1
    have hs0 : (0 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := le_trans zero_le_one hs.2.1
    exact ⟨mul_le_mul hhead htail htail0 hs0, mul_nonneg hs0 htail_nn⟩

theorem lowOkBoundary_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkBoundary OQ F S Pi N PN ng = true) : False := by
  rw [lowOkBoundary_eq, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hchk
  obtain ⟨hN8, hfast | hrest⟩ := hchk
  · exact lowOkFast_kill C b hcl hN8 (Nat.blt_eq.mp hfast)
  · rw [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true] at hrest
    obtain ⟨hled0, hmod_or_gcd⟩ := hrest
    obtain ⟨g, R, hpath, hRinfo, hR0pow, hR1oq, hinj, hR1dich⟩ := led0_setup C b hcl hled0
    set SOQ := sortOQ OQ
    have hSOQ_sort : SOQ.Pairwise (fun a b => a.1 < b.1) := pairwise_sortOQ OQ b.oq_nd
    have hSOQ_mem : ∀ e, e ∈ SOQ ↔ e ∈ OQ := mem_sortOQ OQ
    have hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q := fun q hq => β_sharp_nonneg (C.hP q (hRinfo q hq).1).1.pos
    have hsplitR := Finset.prod_filter_mul_prod_filter_not R (fun q => g q = 1) β_sharp
    obtain ⟨hR0m, hmd⟩ := mPair_bound hN8
      (fun q hq => (C.hP q (hRinfo q (Finset.mem_filter.mp hq).1).1).1)
      (fun q hq => (hRinfo q (Finset.mem_filter.mp hq).1).2.2)
      (fun q hq => hR0pow q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hR0le : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) := by
      have h1 : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤
          ∏ q ∈ R.filter (fun q => g q = 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (fun q hq => β_sharp_le_B (C.hP q (hRinfo q (Finset.mem_filter.mp hq).1).1).1.two_le)
      exact h1.trans hR0m
    have hR1eq : R.filter (fun q => ¬ g q = 1) = R.filter (fun q => g q ∈ SOQ.map Prod.fst) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqR, hne⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (hR1oq q hqR hne)
        exact ⟨hqR, List.mem_map.mpr ⟨e, (hSOQ_mem e).mpr he, heq⟩⟩
      · rintro ⟨hqR, hm⟩
        refine ⟨hqR, fun h1 => ?_⟩
        obtain ⟨e, he, he1⟩ := List.mem_map.mp hm
        have hp := (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1
        rw [he1, h1] at hp; exact Nat.not_prime_one hp
    have hne1 : ∀ e ∈ SOQ, e.1 ≠ 1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.ne_one
    have hge2 : ∀ e ∈ SOQ, 2 ≤ e.1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.two_le
    have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos (fun x hx => (C.hP x (b.xP x hx)).1.pos)
    have hden_pos : 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 := by positivity
    have hlq_ok : ∀ e ∈ SOQ, 4 ≤ liftQ N PN e.1 e.2 ∧
        ∀ q ∈ R, g q = e.1 → (∃ a, 1 ≤ a ∧ q + 1 = 2 ^ a * e.1) →
          ∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2 := by
      intro e he
      have heO := (hSOQ_mem e).mp he
      have hep := (C.hP _ (b.xP _ (b.oq e heO).1)).1
      obtain ⟨k, hk, hk1, hk2⟩ := (b.oq e heO).2
      have hlift4 : 4 ≤ liftQ N PN e.1 e.2 := by
        have := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 (a := N + 1) (by omega)
          (by have h1 : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
              have h2 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * e.1 := Nat.le_mul_of_pos_right _ hep.pos
              omega)
        omega
      refine ⟨hlift4, fun q hq hge ⟨a, ha1, haeq⟩ => ?_⟩
      have hqN := (hRinfo q hq).2.2
      obtain ⟨⟨b0, hb1, hbeq⟩, -, hble⟩ := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 ha1 (by omega)
      have hb_le_a : b0 ≤ a := by
        by_contra hgt
        have : 2 ^ a < 2 ^ b0 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have : 2 ^ a * e.1 < 2 ^ b0 * e.1 := Nat.mul_lt_mul_of_pos_right this hep.pos
        omega
      refine ⟨a - b0, ?_⟩
      rw [hbeq, haeq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb_le_a]
    have hjoint_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
        ∀ q ∈ R, g q = e.1 →
          (∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2) ∨
          match rest with
          | [] => False
          | e2 :: _ => 2 * (e.1 * e2.1) - 1 ≤ q := by
      intro e rest hsuf q hq hge
      have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
      rcases hR1dich q hq e ((hSOQ_mem e).mp he) hge with hsolo | ⟨e', he', hlt, hle⟩
      · exact Or.inl ((hlq_ok e he).2 q hq hge hsolo)
      · right
        have he'r := suffix_mem_gt hSOQ_sort hsuf e' ((hSOQ_mem e').mpr he') hlt
        cases rest with
        | nil => exact absurd he'r List.not_mem_nil
        | cons e2 t =>
          have hsort_suf : (e :: e2 :: t).Pairwise (fun a b => a.1 < b.1) := hSOQ_sort.sublist hsuf.sublist
          have hsort_r := (List.pairwise_cons.mp hsort_suf).2
          have he2le : e2.1 ≤ e'.1 := by
            rcases List.mem_cons.mp he'r with rfl | hm
            · exact le_refl _
            · exact le_of_lt ((List.pairwise_cons.mp hsort_r).1 e' hm)
          have hmul : 2 * (e.1 * e2.1) ≤ 2 * e.1 * e'.1 := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_left _ he2le
          omega
    rcases hmod_or_gcd with hmod | hgcd
    · have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (mod3Step N PN (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases rest with
        | nil =>
          unfold mod3Step
          have hm := mod3Pair_spec (Ljoint := 0) (v := liftQ N PN e.1 e.2) hlv4 (Or.inl rfl)
          refine ⟨hm.1, hm.2.1, fun q hq hge => ?_⟩
          have hqP := (hRinfo q hq).1
          rcases hjoint_ok e [] hsuf q hq hge with hs | hf
          · exact hm.2.2 q (C.hP q hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inl hs)
          · exact False.elim hf
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hsuf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          have hLj4 : 4 ≤ 2 * (e.1 * e2.1) - 1 := by omega
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold mod3Step
          dsimp only at he he2 he_ge he2_ge h4 hLj4 hlv4 ⊢
          cases hb : Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]
            have hm := mod3Pair_spec (Ljoint := 2 * (q * q2) - 1) (v := liftQ N PN q pq) hlv4 (Or.inr hLj4)
            refine ⟨hm.1, hm.2.1, fun q' hq' hge => ?_⟩
            have hqP := (hRinfo q' hq').1
            rcases hjoint_ok (q, pq) ((q2, pq2) :: t) hsuf q' hq' hge with hs | hj
            · exact hm.2.2 q' (C.hP q' hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inl hs)
            · exact hm.2.2 q' (C.hP q' hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inr ⟨by omega, hj⟩)
          · rw [cond_true]
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [Nat.cast_succ, hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (mod3Step N PN) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (mod3Step N PN (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (mod3Pair_spec (Ljoint := 0) hlv4 (Or.inl rfl)).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold mod3Step
          dsimp only at h4 hlv4 ⊢
          cases Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]; exact (mod3Pair_spec (Ljoint := 2 * (q * q2) - 1) hlv4 (Or.inr (by omega))).1
          · rw [cond_true]; omega
      have hlt := lowMod3Loop_lt N PN SOQ _ _ hden_pos hstep_pos_sub hmod
      have hRle : ∏ q ∈ R, β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) * stepProd (mod3Step N PN) SOQ := by
        rw [← hsplitR, hR1eq]
        exact mul_le_mul hR0le hR1le (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt
    · rw [Bool.and_eq_true] at hgcd
      have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (gcd3Step N PN F (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases rest with
        | nil =>
          unfold gcd3Step
          have hg3 := gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 (liftQ N PN e.1 e.2) hlv4
          refine ⟨hg3.1, hg3.2.1, fun q hq hge => ?_⟩
          rcases hjoint_ok e [] hsuf q hq hge with hs | hf
          · exact hg3.2.2 q (hRinfo q hq).1 (hRinfo q hq).2.1 (Or.inl hs)
          · exact False.elim hf
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hsuf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          have hLj4 : 4 ≤ 2 * (e.1 * e2.1) - 1 := by omega
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold gcd3Step
          dsimp only at he he2 he_ge he2_ge h4 hLj4 hlv4 ⊢
          cases hb : Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]
            have hg3 := gcd3Pair_spec C b.fX (2 * (q * q2) - 1) (Or.inr hLj4) 3 (liftQ N PN q pq) hlv4
            refine ⟨hg3.1, hg3.2.1, fun q' hq' hge => ?_⟩
            rcases hjoint_ok (q, pq) ((q2, pq2) :: t) hsuf q' hq' hge with hs | hj
            · exact hg3.2.2 q' (hRinfo q' hq').1 (hRinfo q' hq').2.1 (Or.inl hs)
            · exact hg3.2.2 q' (hRinfo q' hq').1 (hRinfo q' hq').2.1 (Or.inr ⟨by omega, hj⟩)
          · rw [cond_true]
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [Nat.cast_succ, hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (gcd3Step N PN F) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (gcd3Step N PN F (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 _ hlv4).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold gcd3Step
          dsimp only at h4 hlv4 ⊢
          cases Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]; exact (gcd3Pair_spec C b.fX (2 * (q * q2) - 1) (Or.inr (by omega)) 3 _ hlv4).1
          · rw [cond_true]; omega
      have hlt := lowGcd3Loop_lt N PN F SOQ _ _ hden_pos hstep_pos_sub hgcd.2
      have hRle : ∏ q ∈ R, β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) * stepProd (gcd3Step N PN F) SOQ := by
        rw [← hsplitR, hR1eq]
        exact mul_le_mul hR0le hR1le (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt

-- Section 8. Search soundness.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1; omega

theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 7 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right; omega

theorem tele_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (w : Win P X N PN fu F OQ S Pi l)
    (hup : upOkA Pi S = false) (hle : advN N ≤ ngap Pi S) :
    Inv P X (ngap Pi S) (pow2Of (ngap Pi S)) (fuOf (ngap Pi S)) (keepGe (ngap Pi S) F) OQ S Pi := by
  have b := w.base
  obtain ⟨hng_ge1, hng_le_cap⟩ := ngap_bounds Pi S
  have hng_lt : ngap Pi S < 2 ^ 128 := by unfold NGAP_CAP at hng_le_cap; omega
  obtain ⟨hpn, hpn1, hpn2⟩ := pow2Of_spec hng_ge1 hng_lt
  have hfu := fuOf_spec hng_le_cap
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_nd, b.op,
    fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, hpn, hpn1, hpn2, hfu⟩,
    fun p hp hplt => ?_, fun x hx hxng => ?_⟩
  · by_contra hpX
    have := ngap_le C b hup hp hpX; omega
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxng⟩
    · rw [advN_eq] at hle; omega

theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hall : ∀ v ∈ l, dead fu ng F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2; have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_nd, b.op,
    fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]; cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ⟨kp, hkp⟩
    · rw [cond_true]; exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]; cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact live_of_mem C hf hng b.fX hp (by omega) (hall p h)
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true)
    (hy : dead fu ng F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_keepO (y + 1) b.oq_nd⟩
      obtain ⟨e, he, hey⟩ := List.mem_map.mp hm
      dsimp only at hey
      exact hyX (hey ▸ (b.oq e ((mem_keepO _ OQ e).mp he).1).1)
    · rw [cond_true]; exact nodup_keepO (y + 1) b.oq_nd
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h)))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]; exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true) (hyP : y ∉ P) :
    Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem boundary_step_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    (hi : Inv P X N PN fu F OQ S Pi)
    (hrec_contra : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (Nat.mul 2 PN) []) = true → False)
    (h : (mustKill N Pi || (lowOkBoundary OQ F S Pi N PN ng ||
      (isHole holes Pi N S PN fu F OQ || search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (Nat.mul 2 PN) [])))) = true) :
    False := by
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with hm | hlb | hh' | hrec
  · exact C.hmust_kill N Pi X hi.base.hPi hi.cl hm
  · exact lowOkBoundary_sound C hi.base hi.cl hlb
  · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ hh') X hi
  · exact hrec_contra hrec

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 8 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    cases hup : upOkA Pi S
    · rw [hup, Bool.false_or] at h
      have hng_le : ∀ q ∈ P, q ∉ X → ngap Pi S ≤ q := fun q hqP hqX => ngap_le C w.base hup hqP hqX
      cases hng : ngap Pi S with
      | zero => rw [hng] at h; simp at h
      | succ ng0 =>
        rw [hng] at h
        dsimp only at h
        cases htele : Nat.ble (advN N) (ng0 + 1)
        · rw [htele, cond_false, Bool.or_eq_true] at h
          rcases h with hlow | hfl
          · have hcl_max : ∀ p ∈ P, p < maxNat N (ng0 + 1) → p ∈ X := fun p hp hlt => by
              rw [maxNat_eq] at hlt
              rcases lt_max_iff.mp hlt with h1 | h2
              · exact win_cl (by omega) w p hp h1
              · by_contra hpX; have := hng_le p hp hpX; omega
            exact lowOkFast_sound C w.base hcl_max hlow
          · cases hfl_eq : firstLive fu (ng0 + 1) F l with
            | none =>
              rw [hfl_eq] at hfl; dsimp only at hfl
              have hi := adv_inv C (by omega) w (hng ▸ hng_le) (firstLive_none fu (ng0 + 1) F l hfl_eq)
              have hN' : 8 ≤ advN N := by rw [advN_eq]; omega
              cases hn2 : advN N with
              | zero => rw [hn2] at hfl; simp at hfl
              | succ n20 =>
                rw [hn2] at hfl hi hN'; dsimp only at hfl
                cases hpn2 : advP PN (n20 + 1) with
                | zero => rw [hpn2] at hfl; simp at hfl
                | succ pn0 =>
                  cases hfu2 : advFu fu (n20 + 1) with
                  | zero => rw [hpn2, hfu2] at hfl; simp at hfl
                  | succ fu0 =>
                    rw [hpn2, hfu2] at hfl hi; dsimp only at hfl
                    exact boundary_step_sound C holes hh hi
                      (fun hr => sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C (by omega) hi) hr) hfl
            | some yr =>
              rcases yr with ⟨y, r⟩
              rw [hfl_eq] at hfl; dsimp only at hfl
              obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu (ng0 + 1) F l y r hfl_eq
              subst hl
              rw [Bool.and_eq_true, Bool.or_eq_true] at hfl
              by_cases hyP : y ∈ P
              · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN
                  (incl_win C w (hng ▸ hng_le) hpre hy hyP) hfl.1
              · rcases hfl.2 with hmust | hexcl
                · exact absurd (C.hmust y hmust) hyP
                · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN
                    (excl_win C w (hng ▸ hng_le) hpre hyP) hexcl
        · rw [htele, cond_true] at h
          have hle_tele : advN N ≤ ngap Pi S := hng.symm ▸ Nat.le_of_ble_eq_true htele
          have hi := tele_inv C w hup hle_tele
          have hN' : 8 ≤ ng0 + 1 := by rw [advN_eq] at hle_tele; omega
          rw [hng] at hi
          cases hpn2 : pow2Of (ng0 + 1) with
          | zero => rw [hpn2] at h; simp at h
          | succ pn0 =>
            cases hfu2 : fuOf (ng0 + 1) with
            | zero => rw [hpn2, hfu2] at h; simp at h
            | succ fu0 =>
              rw [hpn2, hfu2] at h hi; dsimp only at h
              exact boundary_step_sound C holes hh hi
                (fun hr => sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C (by omega) hi) hr) h
    · exact up_kill C w.base hup

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 8 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C (by omega) i) h

def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hoq_nd : ((mkOQ X).map Prod.fst).Nodup)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, hoq_nd, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1; omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1; omega

def x0 : List ℕ := [5, 7, 11, 13, 23, 31, 43, 61, 103, 137, 547]

set_option maxHeartbeats 40000000 in
private theorem group37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 475705 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)] 71944546406673478327716420313206635888640 35988914774725473538684963040363139495935 → False := by
  have piece23 : ∀ X, Inv P X 3498596 2097152 3 [] [(524287, 262144), (524221, 262144), (786431, 524288), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)] 15550494933977935744389511738263267502179144671968918241280 7778804901858268328748981710730658575949288307474266134595 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece24 : ∀ X, Inv P X 10755245 8388608 4 [] [(10071811, 8388608), (524287, 262144), (499711, 262144), (786431, 524288), (262111, 131072), (131071, 65536), (37, 32), (43, 32)] 149298815582868099329420596597041976706117107338159649674819010560 74683547980798838618265598545481035815498327975456385807825102595 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece25 : ∀ X, Inv P X 357460896 268435456 4 [] [(33554167, 16777216), (40287241, 33554432), (6291437, 4194304), (524221, 262144), (37, 32), (43, 32), (61, 32)] 150054084839866928651423797107051803890479174418458052537204760558701091468788920469870287040586711040 75061348547805733252153323903185718954805351411736860949584713181809118367732526135662028529248149515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece26 : ∀ X, Inv P X 9171730 8388608 4 [] [(3902167, 2097152), (4194271, 2097152), (1048573, 524288), (524221, 262144), (191, 128), (43, 32), (61, 32)] 339347519248774379744956458919073093966514368386460285379882606825308160 169751361012980496009676858334161856126261813852805867531889320648452945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece27 : ∀ X, Inv P X 253924850 134217728 4 [] [(40287241, 33554432), (15990781, 8388608), (4194271, 2097152), (1048573, 524288), (524221, 262144), (37, 32), (43, 32)] 90878445697426609075569403030380114221746973657895448564641149210935959930740956489734330925071728640 45459999992922675113741226390358697462317340897164351597845064662967672516132950597797411175178555235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece28 : ∀ X, Inv P X 7611265 4194304 3 [] [(4194271, 2097152), (1048573, 524288), (524221, 262144), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)] 86963841446286879433421743738115092422088020912082792278518661120 43501818608219611310760625655991108562565829154109977233647181335 → False := by
    refine chunk_sound C [(45459999992922675113741226390358697462317340897164351597845064662967672516132950597797411175178555235, 253924850, 90878445697426609075569403030380114221746973657895448564641149210935959930740956489734330925071728640, 134217728, 4, [], [(40287241, 33554432), (15990781, 8388608), (4194271, 2097152), (1048573, 524288), (524221, 262144), (37, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece27
  have piece29 : ∀ X, Inv P X 7611265 4194304 3 [] [(3902167, 2097152), (1048573, 524288), (524221, 262144), (131071, 65536), (191, 128), (43, 32), (61, 32)] 80907370635183979423594001275804977351615338343927214396177121280 40472196720951148843190356163004692859918163097426434184126233295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece30 : ∀ X, Inv P X 3805633 2097152 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)] 20733953698350245151821756847938114748420708268820618280960 10371723383686846012277372076337248728698224114300191197385 → False := by
    refine chunk_sound C [(75061348547805733252153323903185718954805351411736860949584713181809118367732526135662028529248149515, 357460896, 150054084839866928651423797107051803890479174418458052537204760558701091468788920469870287040586711040, 268435456, 4, [], [(33554167, 16777216), (40287241, 33554432), (6291437, 4194304), (524221, 262144), (37, 32), (43, 32), (61, 32)]), (169751361012980496009676858334161856126261813852805867531889320648452945, 9171730, 339347519248774379744956458919073093966514368386460285379882606825308160, 8388608, 4, [], [(3902167, 2097152), (4194271, 2097152), (1048573, 524288), (524221, 262144), (191, 128), (43, 32), (61, 32)]), (43501818608219611310760625655991108562565829154109977233647181335, 7611265, 86963841446286879433421743738115092422088020912082792278518661120, 4194304, 3, [], [(4194271, 2097152), (1048573, 524288), (524221, 262144), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)]), (40472196720951148843190356163004692859918163097426434184126233295, 7611265, 80907370635183979423594001275804977351615338343927214396177121280, 4194304, 3, [], [(3902167, 2097152), (1048573, 524288), (524221, 262144), (131071, 65536), (191, 128), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece25
    · exact piece26
    · exact piece28
    · exact piece29
  have piece31 : ∀ X, Inv P X 1902817 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)] 20733953698350245151821756847938114748420708268820618280960 10371723383686846012277372076337248728698224114300191197385 → False := by
    refine chunk_sound C [(10371723383686846012277372076337248728698224114300191197385, 3805633, 20733953698350245151821756847938114748420708268820618280960, 2097152, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece30
  have piece32 : ∀ X, Inv P X 951409 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)] 19773476834587015462734873120960575742313568969687040 9891274507055632762122782177623540496177399298189245 → False := by
    refine chunk_sound C [(10371723383686846012277372076337248728698224114300191197385, 1902817, 20733953698350245151821756847938114748420708268820618280960, 1048576, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece31
  have piece33 : ∀ X, Inv P X 3938760 2097152 3 [] [(3902167, 2097152), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (191, 128), (43, 32)] 77124546460944135739673278812287650732572085785259977948927098880 38579915523459036436120445515481520339174823594587131863439091845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece34 : ∀ X, Inv P X 172761624 134217728 4 [] [(63963007, 33554432), (33554167, 16777216), (4534951, 4194304), (1048573, 524288), (262111, 131072), (191, 128), (37, 32)] 806847206441090208218820474426431243739218770740964512212187773783323949521604192501760 403608069938661175974500665206257420881255198798239822387380340950476056430098002491715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece35 : ∀ X, Inv P X 15681505 8388608 4 [] [(10071811, 8388608), (4194271, 2097152), (1048573, 524288), (499711, 262144), (262111, 131072), (37, 32), (43, 32)] 834931529934633549737137651241609834296765651238194083814516904417034240 417656722114583287386283229428539492600410721487926885088213127552805335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece36 : ∀ X, Inv P X 3920377 2097152 3 [] [(1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32)] 19764537677758655121889492920932069232429789231334985564160 9886792524117762370529104857757630654755376588082245548035 → False := by
    refine chunk_sound C [(403608069938661175974500665206257420881255198798239822387380340950476056430098002491715, 172761624, 806847206441090208218820474426431243739218770740964512212187773783323949521604192501760, 134217728, 4, [], [(63963007, 33554432), (33554167, 16777216), (4534951, 4194304), (1048573, 524288), (262111, 131072), (191, 128), (37, 32)]), (417656722114583287386283229428539492600410721487926885088213127552805335, 15681505, 834931529934633549737137651241609834296765651238194083814516904417034240, 8388608, 4, [], [(10071811, 8388608), (4194271, 2097152), (1048573, 524288), (499711, 262144), (262111, 131072), (37, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece34
    · exact piece35
  refine chunk_sound C [(7778804901858268328748981710730658575949288307474266134595, 3498596, 15550494933977935744389511738263267502179144671968918241280, 2097152, 3, [], [(524287, 262144), (524221, 262144), (786431, 524288), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)]), (74683547980798838618265598545481035815498327975456385807825102595, 10755245, 149298815582868099329420596597041976706117107338159649674819010560, 8388608, 4, [], [(10071811, 8388608), (524287, 262144), (499711, 262144), (786431, 524288), (262111, 131072), (131071, 65536), (37, 32), (43, 32)]), (9891274507055632762122782177623540496177399298189245, 951409, 19773476834587015462734873120960575742313568969687040, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)]), (38579915523459036436120445515481520339174823594587131863439091845, 3938760, 77124546460944135739673278812287650732572085785259977948927098880, 2097152, 3, [], [(3902167, 2097152), (1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (191, 128), (43, 32)]), (9886792524117762370529104857757630654755376588082245548035, 3920377, 19764537677758655121889492920932069232429789231334985564160, 2097152, 3, [], [(1048573, 524288), (499711, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece23
  · exact piece24
  · exact piece32
  · exact piece33
  · exact piece36

set_option maxHeartbeats 40000000 in
private theorem group42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 4657 4096 2 [] [(191, 128), (37, 32), (43, 32), (61, 32), (103, 64)] 19389379468800735313920 9701205687763241947295 → False := by
  have piece8 : ∀ X, Inv P X 60523 32768 3 [] [(5503, 4096), (191, 128), (37, 32), (61, 32), (103, 64)] 106719144596279247167815680 53385734899761120435964385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece9 : ∀ X, Inv P X 30262 16384 2 [] [(5503, 4096), (191, 128), (37, 32), (61, 32), (103, 64)] 106719144596279247167815680 53385734899761120435964385 → False := by
    refine chunk_sound C [(53385734899761120435964385, 60523, 106719144596279247167815680, 32768, 3, [], [(5503, 4096), (191, 128), (37, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece8
  have piece10 : ∀ X, Inv P X 179497 131072 3 [] [(131071, 65536), (14207, 8192), (8191, 4096), (191, 128), (43, 32), (61, 32), (103, 64)] 295799018515643653345865439526256640 147969304325517630091569203892586465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece11 : ∀ X, Inv P X 44875 32768 3 [] [(14207, 8192), (8191, 4096), (191, 128), (43, 32), (61, 32), (103, 64)] 2256767414212369181410716549120 1128924814226775031025697552415 → False := by
    refine chunk_sound C [(147969304325517630091569203892586465, 179497, 295799018515643653345865439526256640, 131072, 3, [], [(131071, 65536), (14207, 8192), (8191, 4096), (191, 128), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece10
  have piece12 : ∀ X, Inv P X 25231943 16777216 4 [] [(4194271, 2097152), (1048573, 524288), (499711, 262144), (53147, 32768), (16381, 8192), (191, 128), (37, 32)] 20886371601064631526691995421030865923808177041243732386345123840 10447961747936155915069000807583118083738039775960957404896732915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece13 : ∀ X, Inv P X 487771 262144 3 [] [(131071, 65536), (50263, 32768), (16381, 8192), (191, 128), (37, 32), (43, 32)] 17143036448465164757776178277756268707840 8575472690125876184768997337026859776485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece14 : ∀ X, Inv P X 63241 32768 3 [] [(16381, 8192), (191, 128), (37, 32), (43, 32), (61, 32), (103, 64)] 2602080784039064747316325908480 1301676453990906016979795284445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece15 : ∀ X, Inv P X 31621 16384 2 [] [(16381, 8192), (191, 128), (37, 32), (43, 32), (61, 32), (103, 64)] 2602080784039064747316325908480 1301676453990906016979795284445 → False := by
    refine chunk_sound C [(10447961747936155915069000807583118083738039775960957404896732915, 25231943, 20886371601064631526691995421030865923808177041243732386345123840, 16777216, 4, [], [(4194271, 2097152), (1048573, 524288), (499711, 262144), (53147, 32768), (16381, 8192), (191, 128), (37, 32)]), (8575472690125876184768997337026859776485, 487771, 17143036448465164757776178277756268707840, 262144, 3, [], [(131071, 65536), (50263, 32768), (16381, 8192), (191, 128), (37, 32), (43, 32)]), (1301676453990906016979795284445, 63241, 2602080784039064747316325908480, 32768, 3, [], [(16381, 8192), (191, 128), (37, 32), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece12
    · exact piece13
    · exact piece14
  have piece16 : ∀ X, Inv P X 112715 65536 3 [] [(36671, 32768), (20983, 16384), (8191, 4096), (37, 32), (103, 64)] 122229694826864591708378282820894720 61143876925533099125490519941068585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece17 : ∀ X, Inv P X 22216 16384 2 [] [(20983, 16384), (8191, 4096), (191, 128), (37, 32), (103, 64)] 3333052324030993447545219317760 1667363227769439042444725258135 → False := by
    refine chunk_sound C [(61143876925533099125490519941068585, 112715, 122229694826864591708378282820894720, 65536, 3, [], [(36671, 32768), (20983, 16384), (8191, 4096), (37, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece16
  have piece18 : ∀ X, Inv P X 5205492 4194304 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (196583, 131072), (13183, 8192), (191, 128), (37, 32), (43, 32)] 14136725932856423429740885899039125444958907929722880 7071596315298151275339025516285516773533294273296135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece19 : ∀ X, Inv P X 722444 524288 3 [] [(524287, 262144), (131071, 65536), (169607, 131072), (13183, 8192), (8191, 4096), (43, 32), (61, 32)] 24407720711980874852301897116890103823602810880 12209457439257905682715927883064020343413106265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece20 : ∀ X, Inv P X 991185 524288 3 [] [(524287, 262144), (131071, 65536), (194101, 131072), (13183, 8192), (8191, 4096), (191, 128)] 27932570430857694039087205993718473965667614720 13972700999471712552670846828436381827853964395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece21 : ∀ X, Inv P X 3285745 2097152 3 [] [(524287, 262144), (262111, 131072), (316391, 262144), (131071, 65536), (191, 128), (37, 32), (43, 32), (61, 32)] 11934199409121812888977593417458554734944498158141440 5969829962099646342364745357321605966044976338897895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece22 : ∀ X, Inv P X 8221621 4194304 3 [] [(4194271, 2097152), (524287, 262144), (335743, 262144), (262111, 131072), (13183, 8192), (191, 128), (37, 32)] 53116891069368829226974272795958106720957991942692284661760 26570595906281850007601083151816500484737960641351514650785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece38 : ∀ X, Inv P X 237853 131072 3 [] [(131071, 65536), (13183, 8192), (8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32)] 274480170334336002654271533974814720 137304099311839157985299979933551585 → False := by
    refine chunk_sound C [(5969829962099646342364745357321605966044976338897895, 3285745, 11934199409121812888977593417458554734944498158141440, 2097152, 3, [], [(524287, 262144), (262111, 131072), (316391, 262144), (131071, 65536), (191, 128), (37, 32), (43, 32), (61, 32)]), (26570595906281850007601083151816500484737960641351514650785, 8221621, 53116891069368829226974272795958106720957991942692284661760, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (335743, 262144), (262111, 131072), (13183, 8192), (191, 128), (37, 32)]), (35988914774725473538684963040363139495935, 475705, 71944546406673478327716420313206635888640, 262144, 3, [], [(262111, 131072), (131071, 65536), (13183, 8192), (191, 128), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece21
    · exact piece22
    · exact group37 C
  have piece39 : ∀ X, Inv P X 118927 65536 3 [] [(13183, 8192), (8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32)] 2094117510485351582750484725760 1047555136619383067080437167135 → False := by
    refine chunk_sound C [(7071596315298151275339025516285516773533294273296135, 5205492, 14136725932856423429740885899039125444958907929722880, 4194304, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (196583, 131072), (13183, 8192), (191, 128), (37, 32), (43, 32)]), (12209457439257905682715927883064020343413106265, 722444, 24407720711980874852301897116890103823602810880, 524288, 3, [], [(524287, 262144), (131071, 65536), (169607, 131072), (13183, 8192), (8191, 4096), (43, 32), (61, 32)]), (13972700999471712552670846828436381827853964395, 991185, 27932570430857694039087205993718473965667614720, 524288, 3, [], [(524287, 262144), (131071, 65536), (194101, 131072), (13183, 8192), (8191, 4096), (191, 128)]), (137304099311839157985299979933551585, 237853, 274480170334336002654271533974814720, 131072, 3, [], [(131071, 65536), (13183, 8192), (8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece18
    · exact piece19
    · exact piece20
    · exact piece38
  have piece40 : ∀ X, Inv P X 59464 32768 3 [] [(13183, 8192), (8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32)] 2094117510485351582750484725760 1047555136619383067080437167135 → False := by
    refine chunk_sound C [(1047555136619383067080437167135, 118927, 2094117510485351582750484725760, 65536, 3, [], [(13183, 8192), (8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece39
  have piece41 : ∀ X, Inv P X 21581 16384 2 [] [(8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32), (103, 64)] 158837796608415623691632640 79462575788468714790293345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  refine chunk_sound C [(53385734899761120435964385, 30262, 106719144596279247167815680, 16384, 2, [], [(5503, 4096), (191, 128), (37, 32), (61, 32), (103, 64)]), (1128924814226775031025697552415, 44875, 2256767414212369181410716549120, 32768, 3, [], [(14207, 8192), (8191, 4096), (191, 128), (43, 32), (61, 32), (103, 64)]), (1301676453990906016979795284445, 31621, 2602080784039064747316325908480, 16384, 2, [], [(16381, 8192), (191, 128), (37, 32), (43, 32), (61, 32), (103, 64)]), (1667363227769439042444725258135, 22216, 3333052324030993447545219317760, 16384, 2, [], [(20983, 16384), (8191, 4096), (191, 128), (37, 32), (103, 64)]), (1047555136619383067080437167135, 59464, 2094117510485351582750484725760, 32768, 3, [], [(13183, 8192), (8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32)]), (79462575788468714790293345, 21581, 158837796608415623691632640, 16384, 2, [], [(8191, 4096), (191, 128), (37, 32), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece9
  · exact piece11
  · exact piece15
  · exact piece17
  · exact piece40
  · exact piece41

set_option maxHeartbeats 40000000 in
private theorem group105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 7402 4096 2 [] [(3181, 2048), (1951, 1024), (1531, 1024), (823, 512)] 304060406364740652434488762753351680 152120268696636539301622016442550505 → False := by
  have piece93 : ∀ X, Inv P X 633742 524288 3 [] [(262111, 131072), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)] 85574948364137214284965376508605363043765678243840 42807106188627737218659943895219103266239868516855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece94 : ∀ X, Inv P X 720080 524288 3 [] [(249727, 131072), (131071, 65536), (8191, 4096), (3181, 2048), (1531, 1024), (823, 512)] 81531790627972997226208008579313423659326987304960 40784592051334888396153888272988852056450449027735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece95 : ∀ X, Inv P X 3445763 2097152 3 [] [(195967, 131072), (131071, 65536), (8191, 4096), (3181, 2048), (1951, 1024), (823, 512)] 63980098129895775885865946250604229432306313461760 32004685718900815988375662316020319672868472950935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece96 : ∀ X, Inv P X 56084093 33554432 4 [] [(6514687, 4194304), (3135487, 2097152), (1685503, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (1951, 1024)] 13585657716639002582162045384355751795931665858727712789924810657146358604491743381422080 6795935103803487115740355713584154227633923686121954778650813841467437992689660923360335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece97 : ∀ X, Inv P X 2966737 2097152 3 [] [(1685503, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024)] 665092275917581552753634220662001319479444471987391220666434954757217976320 332698362846623593198782437134653435160448313023869300286160535839382107215 → False := by
    refine chunk_sound C [(6795935103803487115740355713584154227633923686121954778650813841467437992689660923360335, 56084093, 13585657716639002582162045384355751795931665858727712789924810657146358604491743381422080, 33554432, 4, [], [(6514687, 4194304), (3135487, 2097152), (1685503, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (1951, 1024)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece96
  have piece98 : ∀ X, Inv P X 1483369 1048576 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)] 188180942618051090226386377810136237234199833710651054038712320 94133642498796426333751265039418572940185407402564975155718085 → False := by
    refine chunk_sound C [(332698362846623593198782437134653435160448313023869300286160535839382107215, 2966737, 665092275917581552753634220662001319479444471987391220666434954757217976320, 2097152, 3, [], [(1685503, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece97
  have piece99 : ∀ X, Inv P X 1483369 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)] 179463674111747087212143709275774754317959279660425543680 89773094003752172079341414512312040211015739869865975145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece100 : ∀ X, Inv P X 741685 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)] 171170791600295949071526398329506808461611143004160 85624827963408901050164113696078142444029826848535 → False := by
    refine chunk_sound C [(94133642498796426333751265039418572940185407402564975155718085, 1483369, 188180942618051090226386377810136237234199833710651054038712320, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)]), (89773094003752172079341414512312040211015739869865975145, 1483369, 179463674111747087212143709275774754317959279660425543680, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece98
    · exact piece99
  have piece101 : ∀ X, Inv P X 153579 131072 3 [] [(8191, 4096), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)] 2490862848939955424743331944475456962560 1246017120894149893419585936680931186455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece102 : ∀ X, Inv P X 1838313 1048576 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (50893, 32768), (1531, 1024), (823, 512)] 210948587705565532508856940339568830730507523365106250711742545920 105522579098173497429509996508380243619592107427186430094883475435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece103 : ∀ X, Inv P X 82760 65536 3 [] [(50893, 32768), (15607, 8192), (1531, 1024), (823, 512)] 6146492691250519645382759750937005345526282977280 3074688730859785696056340508998375435711418682485 → False := by
    refine chunk_sound C [(105522579098173497429509996508380243619592107427186430094883475435, 1838313, 210948587705565532508856940339568830730507523365106250711742545920, 1048576, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (50893, 32768), (1531, 1024), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece102
  have piece104 : ∀ X, Inv P X 88337 65536 3 [] [(48991, 32768), (15607, 8192), (25447, 16384), (823, 512)] 5916787242695513389920072419497500017448494039040 2959779844252682314571673469363948106241292764695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  refine chunk_sound C [(42807106188627737218659943895219103266239868516855, 633742, 85574948364137214284965376508605363043765678243840, 524288, 3, [], [(262111, 131072), (131071, 65536), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)]), (40784592051334888396153888272988852056450449027735, 720080, 81531790627972997226208008579313423659326987304960, 524288, 3, [], [(249727, 131072), (131071, 65536), (8191, 4096), (3181, 2048), (1531, 1024), (823, 512)]), (32004685718900815988375662316020319672868472950935, 3445763, 63980098129895775885865946250604229432306313461760, 2097152, 3, [], [(195967, 131072), (131071, 65536), (8191, 4096), (3181, 2048), (1951, 1024), (823, 512)]), (85624827963408901050164113696078142444029826848535, 741685, 171170791600295949071526398329506808461611143004160, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)]), (1246017120894149893419585936680931186455, 153579, 2490862848939955424743331944475456962560, 131072, 3, [], [(8191, 4096), (3181, 2048), (1951, 1024), (1531, 1024), (823, 512)]), (3074688730859785696056340508998375435711418682485, 82760, 6146492691250519645382759750937005345526282977280, 65536, 3, [], [(50893, 32768), (15607, 8192), (1531, 1024), (823, 512)]), (2959779844252682314571673469363948106241292764695, 88337, 5916787242695513389920072419497500017448494039040, 65536, 3, [], [(48991, 32768), (15607, 8192), (25447, 16384), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece93
  · exact piece94
  · exact piece95
  · exact piece100
  · exact piece101
  · exact piece103
  · exact piece104

set_option maxHeartbeats 40000000 in
private theorem group115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2929 2048 2 [] [(1951, 1024), (1531, 1024), (823, 512), (37, 32), (43, 32)] 95556381635682166069921044234240 47821524268040408456970140346605 → False := by
  have piece90 : ∀ X, Inv P X 190561 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (4127, 4096), (1531, 1024), (823, 512), (37, 32)] 6610685726592405180503352046971358675080566538240 3306898406061837294828107844044562751130089381045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece91 : ∀ X, Inv P X 11756 8192 2 [] [(8191, 4096), (4127, 4096), (1951, 1024), (1531, 1024), (823, 512), (37, 32)] 3231389641868050280748106306346538762240 1616571096488574853864392065602704497485 → False := by
    refine chunk_sound C [(3306898406061837294828107844044562751130089381045, 190561, 6610685726592405180503352046971358675080566538240, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (4127, 4096), (1531, 1024), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece90
  have piece92 : ∀ X, Inv P X 1423693 1048576 3 [] [(8191, 4096), (3061, 2048), (1951, 1024), (823, 512), (37, 32), (43, 32)] 2396927103536814428209956761151429672960 1199012388260607615139060846331446199855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece106 : ∀ X, Inv P X 339253 262144 3 [] [(131071, 65536), (73483, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 11899657814836717740751517451293982788267180130246705807360 5952584543207217834287612191212191810811750919056105110965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece107 : ∀ X, Inv P X 36855 32768 3 [] [(15607, 8192), (18371, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 1235468731373653849041825193348773209417522872320 618033592115381456501625961947298388956778541505 → False := by
    refine chunk_sound C [(5952584543207217834287612191212191810811750919056105110965, 339253, 11899657814836717740751517451293982788267180130246705807360, 262144, 3, [], [(131071, 65536), (73483, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece106
  have piece108 : ∀ X, Inv P X 32324 16384 2 [] [(15607, 8192), (19751, 16384), (8191, 4096), (5503, 4096), (1531, 1024), (37, 32)] 1328270105709362662000551448890973679099440005120 664459282449017426779359554429322871933228075405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece109 : ∀ X, Inv P X 152025 131072 3 [] [(131071, 65536), (16381, 8192), (14207, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (823, 512)] 131443120687314761141706818317217837635224081782538240 65752043860831983781523032142149386389443780188110905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece110 : ∀ X, Inv P X 281645 262144 3 [] [(131071, 65536), (15607, 8192), (14207, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (823, 512)] 125232830404566523739455501177825418740726252500418560 62645268819730466447605760493408550966366465868741035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece111 : ∀ X, Inv P X 389841 262144 3 [] [(195967, 131072), (131071, 65536), (15607, 8192), (16381, 8192), (5503, 4096), (823, 512), (37, 32)] 28296800293601162706293086406052731810990937875811737272320 14154979712265449914457245800603068166528336562964167547135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece112 : ∀ X, Inv P X 97461 65536 3 [] [(15607, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (823, 512), (37, 32)] 1101646459686653459340473563979947894441424977920 551086400982094803709821723513074677997985373055 → False := by
    refine chunk_sound C [(14154979712265449914457245800603068166528336562964167547135, 389841, 28296800293601162706293086406052731810990937875811737272320, 262144, 3, [], [(195967, 131072), (131071, 65536), (15607, 8192), (16381, 8192), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece111
  have piece113 : ∀ X, Inv P X 11713 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (823, 512), (37, 32)] 4308519522490733707664141741795385016320 2155558697353192978147746434943465677165 → False := by
    refine chunk_sound C [(618033592115381456501625961947298388956778541505, 36855, 1235468731373653849041825193348773209417522872320, 32768, 3, [], [(15607, 8192), (18371, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)]), (664459282449017426779359554429322871933228075405, 32324, 1328270105709362662000551448890973679099440005120, 16384, 2, [], [(15607, 8192), (19751, 16384), (8191, 4096), (5503, 4096), (1531, 1024), (37, 32)]), (65752043860831983781523032142149386389443780188110905, 152025, 131443120687314761141706818317217837635224081782538240, 131072, 3, [], [(131071, 65536), (16381, 8192), (14207, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (823, 512)]), (62645268819730466447605760493408550966366465868741035, 281645, 125232830404566523739455501177825418740726252500418560, 262144, 3, [], [(131071, 65536), (15607, 8192), (14207, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (823, 512)]), (551086400982094803709821723513074677997985373055, 97461, 1101646459686653459340473563979947894441424977920, 65536, 3, [], [(15607, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece107
    · exact piece108
    · exact piece109
    · exact piece110
    · exact piece112
  have piece114 : ∀ X, Inv P X 46849 32768 3 [] [(28411, 16384), (15607, 8192), (16381, 8192), (1531, 1024), (823, 512), (43, 32)] 40398810379075685902706399696251267825959814865879040 20209171813403816956318878546382507559130513459521605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  refine chunk_sound C [(1616571096488574853864392065602704497485, 11756, 3231389641868050280748106306346538762240, 8192, 2, [], [(8191, 4096), (4127, 4096), (1951, 1024), (1531, 1024), (823, 512), (37, 32)]), (1199012388260607615139060846331446199855, 1423693, 2396927103536814428209956761151429672960, 1048576, 3, [], [(8191, 4096), (3061, 2048), (1951, 1024), (823, 512), (37, 32), (43, 32)]), (152120268696636539301622016442550505, 7402, 304060406364740652434488762753351680, 4096, 2, [], [(3181, 2048), (1951, 1024), (1531, 1024), (823, 512)]), (2155558697353192978147746434943465677165, 11713, 4308519522490733707664141741795385016320, 8192, 2, [], [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (823, 512), (37, 32)]), (20209171813403816956318878546382507559130513459521605, 46849, 40398810379075685902706399696251267825959814865879040, 32768, 3, [], [(28411, 16384), (15607, 8192), (16381, 8192), (1531, 1024), (823, 512), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece91
  · exact piece92
  · exact group105 C
  · exact piece113
  · exact piece114

set_option maxHeartbeats 40000000 in
private theorem group136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 5857 4096 2 [] [(3181, 2048), (3061, 2048), (823, 512), (61, 32)] 476963608754526576718444975179694080 238667423106306738494241410728163555 → False := by
  have piece125 : ∀ X, Inv P X 5891047103 4294967296 5 [] [(2147483647, 1073741824), (16777183, 8388608), (131071, 65536), (31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)] 1922194924067648450823484044293987812344695279791856078377089454546857492480 961536921484668323912255686193136684366532073897452706002338013025918169035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece126 : ∀ X, Inv P X 1573786020 1073741824 4 [] [(16777183, 8388608), (131071, 65536), (31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)] 895091762797743291977552717688487755295212976537577844400466165760 447750520860971344994952451059636257321652179220274502980808036405 → False := by
    refine chunk_sound C [(961536921484668323912255686193136684366532073897452706002338013025918169035, 5891047103, 1922194924067648450823484044293987812344695279791856078377089454546857492480, 4294967296, 5, [], [(2147483647, 1073741824), (16777183, 8388608), (131071, 65536), (31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece125
  have piece127 : ∀ X, Inv P X 508236 262144 3 [] [(131071, 65536), (31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)] 101760346075599231546469787511586026912083191560929280 50903538020373927556380818445677604290180135436262805 → False := by
    refine chunk_sound C [(447750520860971344994952451059636257321652179220274502980808036405, 1573786020, 895091762797743291977552717688487755295212976537577844400466165760, 1073741824, 4, [], [(16777183, 8388608), (131071, 65536), (31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece126
  have piece128 : ∀ X, Inv P X 104199 65536 3 [] [(31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)] 776369827847284176227339077084243979736962826240 388366137592403564147529342460785408596715790955 → False := by
    refine chunk_sound C [(50903538020373927556380818445677604290180135436262805, 508236, 101760346075599231546469787511586026912083191560929280, 262144, 3, [], [(131071, 65536), (31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece127
  have piece129 : ∀ X, Inv P X 291206 262144 3 [] [(31231, 16384), (8191, 4096), (6121, 4096), (3181, 2048), (823, 512)] 747082063200420265146773000614545998734625341440 373713115579799122173719085867389952211994553755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece130 : ∀ X, Inv P X 28206 16384 2 [] [(8191, 4096), (6121, 4096), (3181, 2048), (823, 512), (61, 32)] 23920404175218374268275262570906313996369920 11966095084364865747933754470474526983189605 → False := by
    refine chunk_sound C [(373713115579799122173719085867389952211994553755, 291206, 747082063200420265146773000614545998734625341440, 262144, 3, [], [(31231, 16384), (8191, 4096), (6121, 4096), (3181, 2048), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece129
  have piece131 : ∀ X, Inv P X 702800409 536870912 4 [] [(200555743, 134217728), (63963007, 33554432), (6514303, 4194304), (4194271, 2097152), (1048573, 524288), (823, 512)] 1123793009803954508124398628325132765198326517359992616316336759883462866896026718399700094251331203756383997549635635773440 562153432201273624150617685095295563595779921351586243403835390117450340688131860174124877193978030026100565566250871108855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece132 : ∀ X, Inv P X 749569 524288 3 [] [(524287, 262144), (499711, 262144), (391711, 262144), (131071, 65536), (50893, 32768), (823, 512)] 622755662926762969648354323355888769453308720338279757309746540885426831360 311521081998486061382021360354669678437330566232959652876125578176342882985 → False := by
    refine chunk_sound C [(562153432201273624150617685095295563595779921351586243403835390117450340688131860174124877193978030026100565566250871108855, 702800409, 1123793009803954508124398628325132765198326517359992616316336759883462866896026718399700094251331203756383997549635635773440, 536870912, 4, [], [(200555743, 134217728), (63963007, 33554432), (6514303, 4194304), (4194271, 2097152), (1048573, 524288), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece131
  have piece133 : ∀ X, Inv P X 187393 131072 3 [] [(131071, 65536), (50893, 32768), (12241, 8192), (823, 512), (61, 32)] 6068217141061586998552802373971692379924345331454448762880 3035524037203257270590025618430655592930146002253300032055 → False := by
    refine chunk_sound C [(311521081998486061382021360354669678437330566232959652876125578176342882985, 749569, 622755662926762969648354323355888769453308720338279757309746540885426831360, 524288, 3, [], [(524287, 262144), (499711, 262144), (391711, 262144), (131071, 65536), (50893, 32768), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece132
  have piece134 : ∀ X, Inv P X 46849 32768 3 [] [(25447, 16384), (12241, 8192), (823, 512), (61, 32)] 909671526514968005387763824740473281441861468160 455060365492668117967985780780665766345592232685 → False := by
    refine chunk_sound C [(3035524037203257270590025618430655592930146002253300032055, 187393, 6068217141061586998552802373971692379924345331454448762880, 131072, 3, [], [(131071, 65536), (50893, 32768), (12241, 8192), (823, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece133
  have piece135 : ∀ X, Inv P X 23425 16384 2 [] [(12241, 8192), (3181, 2048), (823, 512), (61, 32)] 35746287587038981664090059130009166985297920 17882672436541365110542923754496237919817355 → False := by
    refine chunk_sound C [(455060365492668117967985780780665766345592232685, 46849, 909671526514968005387763824740473281441861468160, 32768, 3, [], [(25447, 16384), (12241, 8192), (823, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece134
  refine chunk_sound C [(388366137592403564147529342460785408596715790955, 104199, 776369827847284176227339077084243979736962826240, 65536, 3, [], [(31231, 16384), (8191, 4096), (6361, 4096), (3061, 2048), (823, 512)]), (11966095084364865747933754470474526983189605, 28206, 23920404175218374268275262570906313996369920, 16384, 2, [], [(8191, 4096), (6121, 4096), (3181, 2048), (823, 512), (61, 32)]), (17882672436541365110542923754496237919817355, 23425, 35746287587038981664090059130009166985297920, 16384, 2, [], [(12241, 8192), (3181, 2048), (823, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece128
  · exact piece130
  · exact piece135

set_option maxHeartbeats 40000000 in
private theorem group172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 339981 262144 3 [] [(131071, 65536), (31231, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 50763990535055026582676127327261152429212844381236887803658240 25393750500388454209742442857292503093317165263658908706207415 → False := by
  have piece162 : ∀ X, Inv P X 765103 524288 3 [] [(524287, 262144), (374771, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 9974538442272220078377637034428893295123342879330093454302959853256048640 4989556158285426809616985270794817382445874745573446212955695657499098955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece163 : ∀ X, Inv P X 11241974 8388608 4 [] [(2096893, 1048576), (524287, 262144), (407221, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (823, 512)] 23827598702127406575131873081579970774175433898782980097265144955594617223355490631680 11919247964738644782760090565989018863946016208809603042845682087435437088999182036055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece164 : ∀ X, Inv P X 679961 524288 3 [] [(524287, 262144), (407221, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (8191, 4096), (823, 512)] 10838193604482133149640576426291726130625334694178218534597461703015792640 5421582908851404700040927283483344040219204687041324809779922516263106205 → False := by
    refine chunk_sound C [(11919247964738644782760090565989018863946016208809603042845682087435437088999182036055, 11241974, 23827598702127406575131873081579970774175433898782980097265144955594617223355490631680, 8388608, 4, [], [(2096893, 1048576), (524287, 262144), (407221, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece163
  have piece165 : ∀ X, Inv P X 1182929115 1073741824 4 [] [(498908287, 268435456), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (31231, 16384), (24481, 16384), (5503, 4096)] 15206838112525135845329974375205897509623104334343026851192349129609751750889549848860643235931151179850224927725542440960 7606895712496462979559158909721804069988682205020355281534012710511491443349036564462724518484251487671595125067194424495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece166 : ∀ X, Inv P X 541258103 536870912 4 [] [(33554167, 16777216), (3897721, 2097152), (1048447, 524288), (1048573, 524288), (31231, 16384), (24481, 16384), (5503, 4096)] 30480227485267063443391772988958438609107861391837665465265530184196402347378021206295621282465347979647563857920 15247082300912878962780505808118204438621967016996763738931465595221695412225206362352374632903725424932849682385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece167 : ∀ X, Inv P X 270629052 268435456 4 [] [(33554167, 16777216), (3897721, 2097152), (1048447, 524288), (1048573, 524288), (31231, 16384), (24481, 16384), (5503, 4096)] 30480227485267063443391772988958438609107861391837665465265530184196402347378021206295621282465347979647563857920 15247082300912878962780505808118204438621967016996763738931465595221695412225206362352374632903725424932849682385 → False := by
    refine chunk_sound C [(7606895712496462979559158909721804069988682205020355281534012710511491443349036564462724518484251487671595125067194424495, 1182929115, 15206838112525135845329974375205897509623104334343026851192349129609751750889549848860643235931151179850224927725542440960, 1073741824, 4, [], [(498908287, 268435456), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (31231, 16384), (24481, 16384), (5503, 4096)]), (15247082300912878962780505808118204438621967016996763738931465595221695412225206362352374632903725424932849682385, 541258103, 30480227485267063443391772988958438609107861391837665465265530184196402347378021206295621282465347979647563857920, 536870912, 4, [], [(33554167, 16777216), (3897721, 2097152), (1048447, 524288), (1048573, 524288), (31231, 16384), (24481, 16384), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece165
    · exact piece166
  have piece168 : ∀ X, Inv P X 2719841 2097152 3 [] [(1948861, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096)] 55565378594761682578300632488678977444065075008946683405284653025306054513693816946593628160 27795407548280362297115127235260758238831133611268982016333329077672282793046435807487694705 → False := by
    refine chunk_sound C [(15247082300912878962780505808118204438621967016996763738931465595221695412225206362352374632903725424932849682385, 270629052, 30480227485267063443391772988958438609107861391837665465265530184196402347378021206295621282465347979647563857920, 268435456, 4, [], [(33554167, 16777216), (3897721, 2097152), (1048447, 524288), (1048573, 524288), (31231, 16384), (24481, 16384), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece167
  have piece169 : ∀ X, Inv P X 1359921 1048576 3 [] [(974431, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096)] 28511705084691313483612812240517274924579100525817981676119013570640740346773561671680 14262385849108973034564870062698549685601555786312611323400349782602393291797842846405 → False := by
    refine chunk_sound C [(27795407548280362297115127235260758238831133611268982016333329077672282793046435807487694705, 2719841, 55565378594761682578300632488678977444065075008946683405284653025306054513693816946593628160, 2097152, 3, [], [(1948861, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece168
  have piece170 : ∀ X, Inv P X 1359921 1048576 3 [] [(974431, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096)] 27190932718807936763273562228814823679186304949214820962677897383151537561272320 13601709989775602685330320409450319325027018420570252451093390524648635137274985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece171 : ∀ X, Inv P X 679961 524288 3 [] [(524287, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 26614951069642929776978101444155095084807143754949925432804371333120 13313613268597161492263236138321314569285976624587938268851366988105 → False := by
    refine chunk_sound C [(14262385849108973034564870062698549685601555786312611323400349782602393291797842846405, 1359921, 28511705084691313483612812240517274924579100525817981676119013570640740346773561671680, 1048576, 3, [], [(974431, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096)]), (13601709989775602685330320409450319325027018420570252451093390524648635137274985, 1359921, 27190932718807936763273562228814823679186304949214820962677897383151537561272320, 1048576, 3, [], [(974431, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece169
    · exact piece170
  refine chunk_sound C [(4989556158285426809616985270794817382445874745573446212955695657499098955, 765103, 9974538442272220078377637034428893295123342879330093454302959853256048640, 524288, 3, [], [(524287, 262144), (374771, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)]), (5421582908851404700040927283483344040219204687041324809779922516263106205, 679961, 10838193604482133149640576426291726130625334694178218534597461703015792640, 524288, 3, [], [(524287, 262144), (407221, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (8191, 4096), (823, 512)]), (13313613268597161492263236138321314569285976624587938268851366988105, 679961, 26614951069642929776978101444155095084807143754949925432804371333120, 524288, 3, [], [(524287, 262144), (131071, 65536), (31231, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece162
  · exact piece164
  · exact piece171

set_option maxHeartbeats 40000000 in
private theorem group176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 11713 8192 2 [] [(8191, 4096), (6121, 4096), (5503, 4096), (823, 512), (37, 32), (61, 32)] 41375834249026377112692346068594705291018240 20700855469745317890876910044332386667240615 → False := by
  have piece141 : ∀ X, Inv P X 1129335506 1073741824 4 [] [(7995391, 4194304), (1685503, 1048576), (1048447, 524288), (1048573, 524288), (783421, 524288), (131071, 65536), (14207, 8192), (5503, 4096)] 2248485543873051535792465240648256436172233246606819836249167044863010503979647447090892992843612160 1124756829984111387517473753815210856849004549496780586840397808961842007627292445093037713618021905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece142 : ∀ X, Inv P X 1000433 524288 3 [] [(524287, 262144), (783421, 524288), (131071, 65536), (14207, 8192), (8191, 4096), (5503, 4096), (823, 512), (61, 32)] 151766028842877388185122028789750747020970873534539818593340967084422594560 75917911145095085607823426730987116993678680309411119087736174273188137435 → False := by
    refine chunk_sound C [(1124756829984111387517473753815210856849004549496780586840397808961842007627292445093037713618021905, 1129335506, 2248485543873051535792465240648256436172233246606819836249167044863010503979647447090892992843612160, 1073741824, 4, [], [(7995391, 4194304), (1685503, 1048576), (1048447, 524288), (1048573, 524288), (783421, 524288), (131071, 65536), (14207, 8192), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece141
  have piece143 : ∀ X, Inv P X 500217 262144 3 [] [(391711, 262144), (131071, 65536), (14207, 8192), (8191, 4096), (5503, 4096), (823, 512), (61, 32)] 369495275369908718077183615300064781615909883692937347292200960 184833187030800271773009646039717999703756969502510552231632905 → False := by
    refine chunk_sound C [(75917911145095085607823426730987116993678680309411119087736174273188137435, 1000433, 151766028842877388185122028789750747020970873534539818593340967084422594560, 524288, 3, [], [(524287, 262144), (783421, 524288), (131071, 65536), (14207, 8192), (8191, 4096), (5503, 4096), (823, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece142
  have piece144 : ∀ X, Inv P X 500217 262144 3 [] [(262111, 131072), (131071, 65536), (12241, 8192), (14207, 8192), (5503, 4096), (823, 512), (61, 32)] 247245796957350078406193202591522802566450278353798693870632960 123679987250371038941197289157354592085367638471405049528824905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece145 : ∀ X, Inv P X 250109 131072 3 [] [(131071, 65536), (12241, 8192), (14207, 8192), (8191, 4096), (5503, 4096), (823, 512), (61, 32)] 943283012442582096226777875837515270443361152308168622080 471861109416892228640527445079964564956707801165937520855 → False := by
    refine chunk_sound C [(184833187030800271773009646039717999703756969502510552231632905, 500217, 369495275369908718077183615300064781615909883692937347292200960, 262144, 3, [], [(391711, 262144), (131071, 65536), (14207, 8192), (8191, 4096), (5503, 4096), (823, 512), (61, 32)]), (123679987250371038941197289157354592085367638471405049528824905, 500217, 247245796957350078406193202591522802566450278353798693870632960, 262144, 3, [], [(262111, 131072), (131071, 65536), (12241, 8192), (14207, 8192), (5503, 4096), (823, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece143
    · exact piece144
  have piece146 : ∀ X, Inv P X 778602 524288 3 [] [(131071, 65536), (60901, 32768), (12241, 8192), (16381, 8192), (5503, 4096), (61, 32)] 66238050421842159677180014886986740401103053087622501645680640 33134211354145305440335792019528488547729192139526539821657465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece147 : ∀ X, Inv P X 127616657 67108864 4 [] [(124725247, 67108864), (63963007, 33554432), (33548287, 16777216), (6267367, 4194304), (1048573, 524288), (5503, 4096)] 71464086985294061787283429562857344986490880109995433835924553079126873871067070293301892382043816758970406162923520 35748382205485117050400671203819086078372345309279748532182980007449937828399714242020919722553016852799748182223865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece148 : ∀ X, Inv P X 897481 524288 3 [] [(524287, 262144), (499711, 262144), (783421, 524288), (60901, 32768), (16381, 8192), (5503, 4096)] 40630292687290099019922829949231275170126902381751582085081183860212981909422080 20324459290842165422663571250572313289092903151288044517420560609311299474410805 → False := by
    refine chunk_sound C [(35748382205485117050400671203819086078372345309279748532182980007449937828399714242020919722553016852799748182223865, 127616657, 71464086985294061787283429562857344986490880109995433835924553079126873871067070293301892382043816758970406162923520, 67108864, 4, [], [(124725247, 67108864), (63963007, 33554432), (33548287, 16777216), (6267367, 4194304), (1048573, 524288), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece147
  have piece149 : ∀ X, Inv P X 112186 65536 3 [] [(60901, 32768), (12241, 8192), (16381, 8192), (5503, 4096), (61, 32)] 505356219649064328591766471000570224007439064694385541120 252795899582251645599223260824503425988427586113835553415 → False := by
    refine chunk_sound C [(33134211354145305440335792019528488547729192139526539821657465, 778602, 66238050421842159677180014886986740401103053087622501645680640, 524288, 3, [], [(131071, 65536), (60901, 32768), (12241, 8192), (16381, 8192), (5503, 4096), (61, 32)]), (20324459290842165422663571250572313289092903151288044517420560609311299474410805, 897481, 40630292687290099019922829949231275170126902381751582085081183860212981909422080, 524288, 3, [], [(524287, 262144), (499711, 262144), (783421, 524288), (60901, 32768), (16381, 8192), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece146
    · exact piece148
  have piece150 : ∀ X, Inv P X 518349 262144 3 [] [(131071, 65536), (72223, 65536), (12241, 8192), (16381, 8192), (5503, 4096), (823, 512)] 78552050074991431160300965406681723732049307185321460031815680 39294135508947905532214116468143479226657122935469455108119195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece151 : ∀ X, Inv P X 5719950 4194304 3 [] [(1048573, 524288), (499711, 262144), (407221, 262144), (131071, 65536), (97927, 65536), (16381, 8192), (823, 512)] 11915242487929548762175068784900255460962848586996989152770575006017314256401496801280 5960346392642594499899099099708940866555949456823496375376900059666989707491156389955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece152 : ∀ X, Inv P X 886129 524288 3 [] [(524287, 262144), (499711, 262144), (407221, 262144), (131071, 65536), (97927, 65536), (16381, 8192), (823, 512)] 11363282408232083536474363072992707678201870909441764866161639527603501761822720 5684245534304807104416286800927489899659775196217618015509554470377350654166335 → False := by
    refine chunk_sound C [(5960346392642594499899099099708940866555949456823496375376900059666989707491156389955, 5719950, 11915242487929548762175068784900255460962848586996989152770575006017314256401496801280, 4194304, 3, [], [(1048573, 524288), (499711, 262144), (407221, 262144), (131071, 65536), (97927, 65536), (16381, 8192), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece151
  have piece153 : ∀ X, Inv P X 631553 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (97927, 65536), (16381, 8192), (5503, 4096), (823, 512), (37, 32)] 27904392219064990438813136502921521131475880255589739420172877515466997760 13958625744509264267845437246427590668604456047742179346127912043773161635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece154 : ∀ X, Inv P X 315777 262144 3 [] [(131071, 65536), (97927, 65536), (16381, 8192), (5503, 4096), (823, 512), (37, 32), (61, 32)] 106508157395654642094953934154097361564467830001719095286824960 53278828184715970605667609810945079686925938796529046569275555 → False := by
    refine chunk_sound C [(5684245534304807104416286800927489899659775196217618015509554470377350654166335, 886129, 11363282408232083536474363072992707678201870909441764866161639527603501761822720, 524288, 3, [], [(524287, 262144), (499711, 262144), (407221, 262144), (131071, 65536), (97927, 65536), (16381, 8192), (823, 512)]), (13958625744509264267845437246427590668604456047742179346127912043773161635, 631553, 27904392219064990438813136502921521131475880255589739420172877515466997760, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (97927, 65536), (16381, 8192), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece152
    · exact piece153
  have piece155 : ∀ X, Inv P X 315777 262144 3 [] [(131071, 65536), (12241, 8192), (16381, 8192), (5503, 4096), (823, 512), (37, 32), (61, 32)] 1087616998158388224970937159485513454420266216012979896320 544066786327733624083936093324058530200311852671163688965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece156 : ∀ X, Inv P X 78945 65536 3 [] [(12241, 8192), (16381, 8192), (5503, 4096), (823, 512), (37, 32), (61, 32)] 8297859177844148444907662654766185412752275207618560 4150931833340202059066735535122632239017874683729915 → False := by
    refine chunk_sound C [(53278828184715970605667609810945079686925938796529046569275555, 315777, 106508157395654642094953934154097361564467830001719095286824960, 262144, 3, [], [(131071, 65536), (97927, 65536), (16381, 8192), (5503, 4096), (823, 512), (37, 32), (61, 32)]), (544066786327733624083936093324058530200311852671163688965, 315777, 1087616998158388224970937159485513454420266216012979896320, 262144, 3, [], [(131071, 65536), (12241, 8192), (16381, 8192), (5503, 4096), (823, 512), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece154
    · exact piece155
  have piece157 : ∀ X, Inv P X 170999930 134217728 4 [] [(67108351, 33554432), (12534271, 8388608), (16777183, 8388608), (262111, 131072), (31231, 16384), (5503, 4096), (823, 512), (37, 32)] 98448098583753004350144463241829600965999010095255031612588010768487053443184571443147167498240 49246557146988381571137207252979177892272267531310959872220679804005073104439720599094462070665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece158 : ∀ X, Inv P X 12489441 8388608 4 [] [(524287, 262144), (262111, 131072), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096), (823, 512), (37, 32)] 6976098054766247609703284125730380282868970063897434855043219378866749440 3489644487445270595898609087451538083070116619047369087586900652619189655 → False := by
    refine chunk_sound C [(49246557146988381571137207252979177892272267531310959872220679804005073104439720599094462070665, 170999930, 98448098583753004350144463241829600965999010095255031612588010768487053443184571443147167498240, 134217728, 4, [], [(67108351, 33554432), (12534271, 8388608), (16777183, 8388608), (262111, 131072), (31231, 16384), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece157
  have piece159 : ∀ X, Inv P X 6244721 4194304 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096), (823, 512), (37, 32)] 6976098054766247609703284125730380282868970063897434855043219378866749440 3489644487445270595898609087451538083070116619047369087586900652619189655 → False := by
    refine chunk_sound C [(3489644487445270595898609087451538083070116619047369087586900652619189655, 12489441, 6976098054766247609703284125730380282868970063897434855043219378866749440, 8388608, 4, [], [(524287, 262144), (262111, 131072), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece158
  have piece160 : ∀ X, Inv P X 299125713 268435456 4 [] [(33554167, 16777216), (3897721, 2097152), (262111, 131072), (31231, 16384), (24481, 16384), (5503, 4096)] 13860829140775500452326206042277475061241885059153508615537853242620444363309750776277970193523671040 6933583507408302176929400063103368368298201377535054717649454144924948351215218339277076369851717755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece161 : ∀ X, Inv P X 483679 262144 3 [] [(262111, 131072), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096), (823, 512), (37, 32)] 13305851087124343127638405086003075185525837066454763135992468602880 6655981337407318121369801439767795278292455504422900219892731753065 → False := by
    refine chunk_sound C [(3489644487445270595898609087451538083070116619047369087586900652619189655, 6244721, 6976098054766247609703284125730380282868970063897434855043219378866749440, 4194304, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096), (823, 512), (37, 32)]), (6933583507408302176929400063103368368298201377535054717649454144924948351215218339277076369851717755, 299125713, 13860829140775500452326206042277475061241885059153508615537853242620444363309750776277970193523671040, 268435456, 4, [], [(33554167, 16777216), (3897721, 2097152), (262111, 131072), (31231, 16384), (24481, 16384), (5503, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece159
    · exact piece160
  have piece173 : ∀ X, Inv P X 148015 131072 3 [] [(31231, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 387298511772575581227692621820534915384009127664466001920 193740419317686247985766819947146989748435315696522561865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece174 : ∀ X, Inv P X 46849 32768 3 [] [(31231, 16384), (12241, 8192), (8191, 4096), (5503, 4096), (823, 512), (37, 32)] 15819725176561374937819321208256470688016057824706560 7913909534646715738154765734534822505144206351722665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece175 : ∀ X, Inv P X 23425 16384 2 [] [(12241, 8192), (8191, 4096), (5503, 4096), (823, 512), (37, 32), (61, 32)] 506522962876580908613579700571736382172645294080 253399171805152436302224255852672745193692368215 → False := by
    refine chunk_sound C [(6655981337407318121369801439767795278292455504422900219892731753065, 483679, 13305851087124343127638405086003075185525837066454763135992468602880, 262144, 3, [], [(262111, 131072), (131071, 65536), (31231, 16384), (24481, 16384), (5503, 4096), (823, 512), (37, 32)]), (25393750500388454209742442857292503093317165263658908706207415, 339981, 50763990535055026582676127327261152429212844381236887803658240, 262144, 3, [], [(131071, 65536), (31231, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)]), (193740419317686247985766819947146989748435315696522561865, 148015, 387298511772575581227692621820534915384009127664466001920, 131072, 3, [], [(31231, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (823, 512), (37, 32)]), (7913909534646715738154765734534822505144206351722665, 46849, 15819725176561374937819321208256470688016057824706560, 32768, 3, [], [(31231, 16384), (12241, 8192), (8191, 4096), (5503, 4096), (823, 512), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece161
    · exact group172 C
    · exact piece173
    · exact piece174
  refine chunk_sound C [(471861109416892228640527445079964564956707801165937520855, 250109, 943283012442582096226777875837515270443361152308168622080, 131072, 3, [], [(131071, 65536), (12241, 8192), (14207, 8192), (8191, 4096), (5503, 4096), (823, 512), (61, 32)]), (252795899582251645599223260824503425988427586113835553415, 112186, 505356219649064328591766471000570224007439064694385541120, 65536, 3, [], [(60901, 32768), (12241, 8192), (16381, 8192), (5503, 4096), (61, 32)]), (39294135508947905532214116468143479226657122935469455108119195, 518349, 78552050074991431160300965406681723732049307185321460031815680, 262144, 3, [], [(131071, 65536), (72223, 65536), (12241, 8192), (16381, 8192), (5503, 4096), (823, 512)]), (4150931833340202059066735535122632239017874683729915, 78945, 8297859177844148444907662654766185412752275207618560, 65536, 3, [], [(12241, 8192), (16381, 8192), (5503, 4096), (823, 512), (37, 32), (61, 32)]), (253399171805152436302224255852672745193692368215, 23425, 506522962876580908613579700571736382172645294080, 16384, 2, [], [(12241, 8192), (8191, 4096), (5503, 4096), (823, 512), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece145
  · exact piece149
  · exact piece150
  · exact piece156
  · exact piece175

set_option maxHeartbeats 40000000 in
private theorem group187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2929 2048 2 [] [(1531, 1024), (823, 512), (37, 32), (43, 32), (61, 32)] 48953064362542093273525125120 24511288707350286241399354355 → False := by
  have piece116 : ∀ X, Inv P X 232235 131072 3 [] [(131071, 65536), (167863, 131072), (12241, 8192), (8191, 4096), (4937, 4096), (37, 32)] 209810669914801899151546597109200793563841659944482309375262720 104953754573314442564647670685223591971485143810546879719559615 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece117 : ∀ X, Inv P X 223553 131072 3 [] [(131071, 65536), (20983, 16384), (12241, 8192), (8191, 4096), (4937, 4096), (37, 32)] 1249884846749761111087228930021927236118772696614415892480 625234593527545930697340513902549054714172532425530818105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece118 : ∀ X, Inv P X 23425 16384 2 [] [(12241, 8192), (8191, 4096), (4937, 4096), (37, 32), (43, 32), (61, 32)] 454435027377281345700191962467884130662885621760 227336309504277226608046729264881944942987319985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece119 : ∀ X, Inv P X 11713 8192 2 [] [(8191, 4096), (6121, 4096), (4937, 4096), (37, 32), (43, 32), (61, 32)] 37120979200888853594199637515755932908257280 18571710604058265387472161528051788656399585 → False := by
    refine chunk_sound C [(104953754573314442564647670685223591971485143810546879719559615, 232235, 209810669914801899151546597109200793563841659944482309375262720, 131072, 3, [], [(131071, 65536), (167863, 131072), (12241, 8192), (8191, 4096), (4937, 4096), (37, 32)]), (625234593527545930697340513902549054714172532425530818105, 223553, 1249884846749761111087228930021927236118772696614415892480, 131072, 3, [], [(131071, 65536), (20983, 16384), (12241, 8192), (8191, 4096), (4937, 4096), (37, 32)]), (227336309504277226608046729264881944942987319985, 23425, 454435027377281345700191962467884130662885621760, 16384, 2, [], [(12241, 8192), (8191, 4096), (4937, 4096), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece116
    · exact piece117
    · exact piece118
  have piece120 : ∀ X, Inv P X 310033 262144 3 [] [(262111, 131072), (131071, 65536), (97927, 65536), (4127, 4096), (823, 512), (37, 32), (61, 32)] 1278097888747855705139447209849168338773613960020629143441899520 639343799253334557358657282005891294079122364021820152605109345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece121 : ∀ X, Inv P X 620065 524288 3 [] [(524287, 262144), (264127, 262144), (131071, 65536), (97927, 65536), (8191, 4096), (823, 512), (37, 32), (61, 32)] 675245305723871134362225151598533262797125505799252104064653527613440 337777796311814330083146260931483990812554275164383365135157614121855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece122 : ∀ X, Inv P X 310033 262144 3 [] [(264127, 262144), (262111, 131072), (131071, 65536), (12241, 8192), (823, 512), (37, 32), (61, 32)] 3447241229874945181021484280727076372269392901236916248662507520 1724426967694154795219603091326907286358576823981039870997066345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece123 : ∀ X, Inv P X 77509 65536 3 [] [(12241, 8192), (8191, 4096), (4127, 4096), (823, 512), (37, 32), (61, 32)] 379892222157435681460184775428802286629483970560 190037866988890442416732601109209598294451826935 → False := by
    refine chunk_sound C [(639343799253334557358657282005891294079122364021820152605109345, 310033, 1278097888747855705139447209849168338773613960020629143441899520, 262144, 3, [], [(262111, 131072), (131071, 65536), (97927, 65536), (4127, 4096), (823, 512), (37, 32), (61, 32)]), (337777796311814330083146260931483990812554275164383365135157614121855, 620065, 675245305723871134362225151598533262797125505799252104064653527613440, 524288, 3, [], [(524287, 262144), (264127, 262144), (131071, 65536), (97927, 65536), (8191, 4096), (823, 512), (37, 32), (61, 32)]), (1724426967694154795219603091326907286358576823981039870997066345, 310033, 3447241229874945181021484280727076372269392901236916248662507520, 262144, 3, [], [(264127, 262144), (262111, 131072), (131071, 65536), (12241, 8192), (823, 512), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece120
    · exact piece121
    · exact piece122
  have piece124 : ∀ X, Inv P X 38755 32768 3 [] [(12241, 8192), (8191, 4096), (4127, 4096), (823, 512), (37, 32), (61, 32)] 379892222157435681460184775428802286629483970560 190037866988890442416732601109209598294451826935 → False := by
    refine chunk_sound C [(190037866988890442416732601109209598294451826935, 77509, 379892222157435681460184775428802286629483970560, 65536, 3, [], [(12241, 8192), (8191, 4096), (4127, 4096), (823, 512), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece123
  have piece137 : ∀ X, Inv P X 123139 65536 3 [] [(33023, 32768), (12241, 8192), (8191, 4096), (4513, 4096), (823, 512)] 13718667926549317328890192610284908174763925144862720 6862581835072460513136414823808095738184584913687095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece138 : ∀ X, Inv P X 352357 262144 3 [] [(24481, 16384), (8191, 4096), (4513, 4096), (823, 512), (43, 32)] 10170192229220578574548500953397381357030354148392960 5087450137916267626263288353621596819383363815279465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece139 : ∀ X, Inv P X 23425 16384 2 [] [(12241, 8192), (8191, 4096), (4513, 4096), (823, 512), (43, 32)] 415415089830102874542459805301747461687376609280 207812186508568588957284765884628765956593432265 → False := by
    refine chunk_sound C [(6862581835072460513136414823808095738184584913687095, 123139, 13718667926549317328890192610284908174763925144862720, 65536, 3, [], [(33023, 32768), (12241, 8192), (8191, 4096), (4513, 4096), (823, 512)]), (5087450137916267626263288353621596819383363815279465, 352357, 10170192229220578574548500953397381357030354148392960, 262144, 3, [], [(24481, 16384), (8191, 4096), (4513, 4096), (823, 512), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece137
    · exact piece138
  have piece140 : ∀ X, Inv P X 24121960 16777216 4 [] [(7995391, 4194304), (4194271, 2097152), (6267367, 4194304), (1048573, 524288), (56821, 32768), (5503, 4096), (823, 512)] 3295744880663580876073596442335067059051989260485741112934844016313527327591639969886658651251654975815680 1648625994018030161071531976388101206815362129792130950802470498462557736646624004552033343129822038024465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece177 : ∀ X, Inv P X 5857 4096 2 [] [(5503, 4096), (3061, 2048), (823, 512), (37, 32), (61, 32)] 825018134061883808377850767878389760 412884888196795341695633600514644465 → False := by
    refine chunk_sound C [(1648625994018030161071531976388101206815362129792130950802470498462557736646624004552033343129822038024465, 24121960, 3295744880663580876073596442335067059051989260485741112934844016313527327591639969886658651251654975815680, 16777216, 4, [], [(7995391, 4194304), (4194271, 2097152), (6267367, 4194304), (1048573, 524288), (56821, 32768), (5503, 4096), (823, 512)]), (20700855469745317890876910044332386667240615, 11713, 41375834249026377112692346068594705291018240, 8192, 2, [], [(8191, 4096), (6121, 4096), (5503, 4096), (823, 512), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece140
    · exact group176 C
  have piece178 : ∀ X, Inv P X 25436525 16777216 4 [] [(16777183, 8388608), (4194271, 2097152), (283111, 262144), (56821, 32768), (12241, 8192), (16381, 8192), (61, 32)] 23671331638034951554510557365161218676480093393558605562181728995920761759305039278757642240 11841078802369514909089257507409546355828298701273334763979896137163055482097244861978109915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece179 : ∀ X, Inv P X 6359132 4194304 3 [] [(4194271, 2097152), (524287, 262144), (283111, 262144), (56821, 32768), (12241, 8192), (16381, 8192), (61, 32)] 1410924004769510279824704632503358053203689808346776524724395285640353098547708559360 705784684018140286667270513018159625237937662197124199216274635447622850754935728005 → False := by
    refine chunk_sound C [(11841078802369514909089257507409546355828298701273334763979896137163055482097244861978109915, 25436525, 23671331638034951554510557365161218676480093393558605562181728995920761759305039278757642240, 16777216, 4, [], [(16777183, 8388608), (4194271, 2097152), (283111, 262144), (56821, 32768), (12241, 8192), (16381, 8192), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece178
  have piece180 : ∀ X, Inv P X 434212 262144 3 [] [(283111, 262144), (131071, 65536), (56821, 32768), (12241, 8192), (16381, 8192), (61, 32)] 641618848634390583493110290168810041907920943498791770139024233867509760 320956852753821199684429829900539723672507665740155391542901397114702565 → False := by
    refine chunk_sound C [(705784684018140286667270513018159625237937662197124199216274635447622850754935728005, 6359132, 1410924004769510279824704632503358053203689808346776524724395285640353098547708559360, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (283111, 262144), (56821, 32768), (12241, 8192), (16381, 8192), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece179
  have piece181 : ∀ X, Inv P X 4065789 2097152 3 [] [(1132447, 1048576), (524287, 262144), (391711, 262144), (131071, 65536), (56821, 32768), (16381, 8192), (61, 32)] 527076797838837739403352668598655871375555750516068129155994009095026734497257226240 263659030855771492781101138181709677038797965722078854540791318973505197359595682285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece182 : ∀ X, Inv P X 749569 524288 3 [] [(524287, 262144), (391711, 262144), (131071, 65536), (56821, 32768), (16381, 8192), (823, 512), (43, 32), (61, 32)] 465431346815781156753645790887224730297157794897485914722789928628093064314880 232822402157250178402257357899936753807284549053579420971393203367137885799155 → False := by
    refine chunk_sound C [(263659030855771492781101138181709677038797965722078854540791318973505197359595682285, 4065789, 527076797838837739403352668598655871375555750516068129155994009095026734497257226240, 2097152, 3, [], [(1132447, 1048576), (524287, 262144), (391711, 262144), (131071, 65536), (56821, 32768), (16381, 8192), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece181
  have piece183 : ∀ X, Inv P X 749569 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (56821, 32768), (12241, 8192), (16381, 8192), (823, 512), (43, 32)] 593756712023138513509103232619467477193073778704283967348344704309803226234880 297014675116097438927092745859920439256982748230489381286294919080127543139155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece184 : ∀ X, Inv P X 93697 65536 3 [] [(56821, 32768), (12241, 8192), (16381, 8192), (823, 512), (43, 32), (61, 32)] 17290554038395197124738026540263287932169513699126219206819840 8649346508815985511381512890388986657486807649515576921736365 → False := by
    refine chunk_sound C [(320956852753821199684429829900539723672507665740155391542901397114702565, 434212, 641618848634390583493110290168810041907920943498791770139024233867509760, 262144, 3, [], [(283111, 262144), (131071, 65536), (56821, 32768), (12241, 8192), (16381, 8192), (61, 32)]), (232822402157250178402257357899936753807284549053579420971393203367137885799155, 749569, 465431346815781156753645790887224730297157794897485914722789928628093064314880, 524288, 3, [], [(524287, 262144), (391711, 262144), (131071, 65536), (56821, 32768), (16381, 8192), (823, 512), (43, 32), (61, 32)]), (297014675116097438927092745859920439256982748230489381286294919080127543139155, 749569, 593756712023138513509103232619467477193073778704283967348344704309803226234880, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (56821, 32768), (12241, 8192), (16381, 8192), (823, 512), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece180
    · exact piece182
    · exact piece183
  have piece185 : ∀ X, Inv P X 11713 8192 2 [] [(8191, 4096), (6121, 4096), (7103, 4096), (823, 512), (43, 32), (61, 32)] 53403693042347998366381981553651305666314240 26719639542358893872233089595655631927568615 → False := by
    refine chunk_sound C [(8649346508815985511381512890388986657486807649515576921736365, 93697, 17290554038395197124738026540263287932169513699126219206819840, 65536, 3, [], [(56821, 32768), (12241, 8192), (16381, 8192), (823, 512), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece184
  have piece186 : ∀ X, Inv P X 5857 4096 2 [] [(3061, 2048), (823, 512), (37, 32), (43, 32), (61, 32)] 149894283078103889603533933117440 75029054733199226184923423680655 → False := by
    refine chunk_sound C [(26719639542358893872233089595655631927568615, 11713, 53403693042347998366381981553651305666314240, 8192, 2, [], [(8191, 4096), (6121, 4096), (7103, 4096), (823, 512), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece185
  refine chunk_sound C [(18571710604058265387472161528051788656399585, 11713, 37120979200888853594199637515755932908257280, 8192, 2, [], [(8191, 4096), (6121, 4096), (4937, 4096), (37, 32), (43, 32), (61, 32)]), (190037866988890442416732601109209598294451826935, 38755, 379892222157435681460184775428802286629483970560, 32768, 3, [], [(12241, 8192), (8191, 4096), (4127, 4096), (823, 512), (37, 32), (61, 32)]), (238667423106306738494241410728163555, 5857, 476963608754526576718444975179694080, 4096, 2, [], [(3181, 2048), (3061, 2048), (823, 512), (61, 32)]), (207812186508568588957284765884628765956593432265, 23425, 415415089830102874542459805301747461687376609280, 16384, 2, [], [(12241, 8192), (8191, 4096), (4513, 4096), (823, 512), (43, 32)]), (412884888196795341695633600514644465, 5857, 825018134061883808377850767878389760, 4096, 2, [], [(5503, 4096), (3061, 2048), (823, 512), (37, 32), (61, 32)]), (75029054733199226184923423680655, 5857, 149894283078103889603533933117440, 4096, 2, [], [(3061, 2048), (823, 512), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece119
  · exact piece124
  · exact group136 C
  · exact piece139
  · exact piece177
  · exact piece186

set_option maxHeartbeats 40000000 in
private theorem group190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 733 512 2 [] [(383, 256), (37, 32), (43, 32), (61, 32), (103, 64)] 38778758937601470627840 19453203028341998250335 → False := by
  have piece66 : ∀ X, Inv P X 11895 8192 2 [] [(8191, 4096), (3547, 2048), (823, 512), (383, 256), (43, 32), (61, 32)] 824722110919425043131457898576609280 412584291518179914103702460448514795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece67 : ∀ X, Inv P X 27030671 16777216 4 [] [(524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (3061, 2048), (1951, 1024), (43, 32), (103, 64)] 165078661810383975520092247075214013799633606616178984222720 82577077907117693503067469033459765609866013931363849598605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece68 : ∀ X, Inv P X 41324 32768 3 [] [(15607, 8192), (8191, 4096), (3061, 2048), (887, 512), (43, 32), (103, 64)] 40316965473323189855345743390424447487836160 20168188197762320540564533622906876435101465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece69 : ∀ X, Inv P X 835221 524288 3 [] [(524287, 262144), (131071, 65536), (13183, 8192), (8191, 4096), (3061, 2048), (1951, 1024), (887, 512), (43, 32)] 2340278908487916038208061760081636528414303195737620480 1170677871067486634188055149564018861170644344468118545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece70 : ∀ X, Inv P X 5857 4096 2 [] [(3061, 2048), (1951, 1024), (887, 512), (43, 32), (103, 64)] 315319360224261417166766061712834560 157764951750700351499852766520108945 → False := by
    refine chunk_sound C [(82577077907117693503067469033459765609866013931363849598605, 27030671, 165078661810383975520092247075214013799633606616178984222720, 16777216, 4, [], [(524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (3061, 2048), (1951, 1024), (43, 32), (103, 64)]), (20168188197762320540564533622906876435101465, 41324, 40316965473323189855345743390424447487836160, 32768, 3, [], [(15607, 8192), (8191, 4096), (3061, 2048), (887, 512), (43, 32), (103, 64)]), (1170677871067486634188055149564018861170644344468118545, 835221, 2340278908487916038208061760081636528414303195737620480, 524288, 3, [], [(524287, 262144), (131071, 65536), (13183, 8192), (8191, 4096), (3061, 2048), (1951, 1024), (887, 512), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece67
    · exact piece68
    · exact piece69
  have piece71 : ∀ X, Inv P X 2929 2048 2 [] [(1951, 1024), (1531, 1024), (887, 512), (43, 32), (103, 64)] 102978236520006994502536270970880 51540330529467609114620309219245 → False := by
    refine chunk_sound C [(157764951750700351499852766520108945, 5857, 315319360224261417166766061712834560, 4096, 2, [], [(3061, 2048), (1951, 1024), (887, 512), (43, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece70
  have piece72 : ∀ X, Inv P X 307387 262144 3 [] [(131071, 65536), (12241, 8192), (5503, 4096), (3547, 2048), (61, 32), (103, 64)] 30987638900777958225626231660856822666918609844961280 15501004814613361887886685012663091161699778305708845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece73 : ∀ X, Inv P X 394655 262144 3 [] [(391711, 262144), (131071, 65536), (16381, 8192), (3547, 2048), (43, 32), (61, 32), (103, 64)] 295960534339127599253298698775399749592255846084874039417896960 148048305890675923896425026450477032331126255664831008755947815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece74 : ∀ X, Inv P X 196589 131072 3 [] [(131071, 65536), (12241, 8192), (16381, 8192), (3547, 2048), (43, 32), (61, 32), (103, 64)] 755556465819601133621892356566558465383383317551859630080 377952893563560696269507433925718277840362552148984860665 → False := by
    refine chunk_sound C [(148048305890675923896425026450477032331126255664831008755947815, 394655, 295960534339127599253298698775399749592255846084874039417896960, 262144, 3, [], [(391711, 262144), (131071, 65536), (16381, 8192), (3547, 2048), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece73
  have piece75 : ∀ X, Inv P X 76615 65536 3 [] [(20983, 16384), (12241, 8192), (8191, 4096), (3547, 2048), (103, 64)] 7383773331825997858450000512938539776101700002119680 3693671190311541839701119132971788975304572497831445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece76 : ∀ X, Inv P X 11713 8192 2 [] [(8191, 4096), (6121, 4096), (3547, 2048), (43, 32), (61, 32), (103, 64)] 28743371194516186013944670896898487940546560 14380492286324448665861951083230657413689315 → False := by
    refine chunk_sound C [(377952893563560696269507433925718277840362552148984860665, 196589, 755556465819601133621892356566558465383383317551859630080, 131072, 3, [], [(131071, 65536), (12241, 8192), (16381, 8192), (3547, 2048), (43, 32), (61, 32), (103, 64)]), (3693671190311541839701119132971788975304572497831445, 76615, 7383773331825997858450000512938539776101700002119680, 65536, 3, [], [(20983, 16384), (12241, 8192), (8191, 4096), (3547, 2048), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece74
    · exact piece75
  have piece77 : ∀ X, Inv P X 2929 2048 2 [] [(1531, 1024), (887, 512), (43, 32), (61, 32), (103, 64)] 52755244118856042265643581440 26417391352879348597960178995 → False := by
    refine chunk_sound C [(15501004814613361887886685012663091161699778305708845, 307387, 30987638900777958225626231660856822666918609844961280, 262144, 3, [], [(131071, 65536), (12241, 8192), (5503, 4096), (3547, 2048), (61, 32), (103, 64)]), (14380492286324448665861951083230657413689315, 11713, 28743371194516186013944670896898487940546560, 8192, 2, [], [(8191, 4096), (6121, 4096), (3547, 2048), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece72
    · exact piece76
  have piece78 : ∀ X, Inv P X 2925360 2097152 3 [] [(1048573, 524288), (131071, 65536), (8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)] 37997016787415579246713722729933866101720155810693120 19007201909108417448904310596113213063260685833345155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece79 : ∀ X, Inv P X 2926341 2097152 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)] 37992450944551637967428630853667649633327065061130240 19004917940857711336312662763167762183974292948524545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece80 : ∀ X, Inv P X 1543787 1048576 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)] 36236848126518089564221240208067209468974202880 18126732148461211044824070995641899098356228735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece81 : ∀ X, Inv P X 624439 524288 3 [] [(131071, 65536), (8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)] 69116302731548480156366806427130145013760 34574063725519059303061245073102898027905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece82 : ∀ X, Inv P X 184633 131072 3 [] [(8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)] 527315542080295411349234057824174080 263781185201295933525045548390589055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece83 : ∀ X, Inv P X 47245 32768 3 [] [(16381, 8192), (6121, 4096), (1951, 1024), (1031, 1024), (37, 32), (103, 64)] 301070052791654539088356942798826404272270213120 150607045928314895571193911210990573246007621435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece84 : ∀ X, Inv P X 220513 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (6121, 4096), (1031, 1024), (37, 32), (103, 64)] 37597400598217364449349859833444359894016372936540160 18807493616750663164603407302777118543584026949558095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece85 : ∀ X, Inv P X 110257 65536 3 [] [(15607, 8192), (8191, 4096), (6121, 4096), (1031, 1024), (37, 32), (103, 64)] 286845402513255038828657988231234435226565345280 143490883694720137670448896420849146978233376945 → False := by
    refine chunk_sound C [(18807493616750663164603407302777118543584026949558095, 220513, 37597400598217364449349859833444359894016372936540160, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (6121, 4096), (1031, 1024), (37, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece84
  have piece86 : ∀ X, Inv P X 12164 8192 2 [] [(8191, 4096), (6121, 4096), (1951, 1024), (1031, 1024), (37, 32), (103, 64)] 18378101134883075270928881870273861816156160 9194008053739997287784256834808044273610135 → False := by
    refine chunk_sound C [(150607045928314895571193911210990573246007621435, 47245, 301070052791654539088356942798826404272270213120, 32768, 3, [], [(16381, 8192), (6121, 4096), (1951, 1024), (1031, 1024), (37, 32), (103, 64)]), (143490883694720137670448896420849146978233376945, 110257, 286845402513255038828657988231234435226565345280, 65536, 3, [], [(15607, 8192), (8191, 4096), (6121, 4096), (1031, 1024), (37, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece83
    · exact piece85
  have piece87 : ∀ X, Inv P X 2929 2048 2 [] [(1951, 1024), (2297, 2048), (823, 512), (37, 32), (43, 32)] 143334572453523249104881566351360 71747904143493676176133515595135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece88 : ∀ X, Inv P X 223922 131072 3 [] [(131071, 65536), (60901, 32768), (8191, 4096), (3061, 2048), (2063, 2048), (61, 32)] 20231411665306438353253460718845010562034360647680 10120376408406874938238429446314016624985253428165 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece89 : ∀ X, Inv P X 122224 65536 3 [] [(8191, 4096), (6121, 4096), (2927, 2048), (823, 512), (37, 32), (43, 32)] 22010981591778566894252032937653578686791680 11010613112837460560893460966701961798112535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece188 : ∀ X, Inv P X 1465 1024 2 [] [(823, 512), (383, 256), (37, 32), (43, 32), (61, 32)] 31953697364583611797340160 16009986092325464560025705 → False := by
    refine chunk_sound C [(71747904143493676176133515595135, 2929, 143334572453523249104881566351360, 2048, 2, [], [(1951, 1024), (2297, 2048), (823, 512), (37, 32), (43, 32)]), (10120376408406874938238429446314016624985253428165, 223922, 20231411665306438353253460718845010562034360647680, 131072, 3, [], [(131071, 65536), (60901, 32768), (8191, 4096), (3061, 2048), (2063, 2048), (61, 32)]), (11010613112837460560893460966701961798112535, 122224, 22010981591778566894252032937653578686791680, 65536, 3, [], [(8191, 4096), (6121, 4096), (2927, 2048), (823, 512), (37, 32), (43, 32)]), (47821524268040408456970140346605, 2929, 95556381635682166069921044234240, 2048, 2, [], [(1951, 1024), (1531, 1024), (823, 512), (37, 32), (43, 32)]), (24511288707350286241399354355, 2929, 48953064362542093273525125120, 2048, 2, [], [(1531, 1024), (823, 512), (37, 32), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece87
    · exact piece88
    · exact piece89
    · exact group115 C
    · exact group187 C
  have piece189 : ∀ X, Inv P X 2929 2048 2 [] [(1951, 1024), (1531, 1024), (37, 32), (43, 32), (103, 64)] 115966482567575444259612917760 58106347834800010275783888635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  refine chunk_sound C [(412584291518179914103702460448514795, 11895, 824722110919425043131457898576609280, 8192, 2, [], [(8191, 4096), (3547, 2048), (823, 512), (383, 256), (43, 32), (61, 32)]), (51540330529467609114620309219245, 2929, 102978236520006994502536270970880, 2048, 2, [], [(1951, 1024), (1531, 1024), (887, 512), (43, 32), (103, 64)]), (26417391352879348597960178995, 2929, 52755244118856042265643581440, 2048, 2, [], [(1531, 1024), (887, 512), (43, 32), (61, 32), (103, 64)]), (19007201909108417448904310596113213063260685833345155, 2925360, 37997016787415579246713722729933866101720155810693120, 2097152, 3, [], [(1048573, 524288), (131071, 65536), (8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)]), (19004917940857711336312662763167762183974292948524545, 2926341, 37992450944551637967428630853667649633327065061130240, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)]), (18126732148461211044824070995641899098356228735, 1543787, 36236848126518089564221240208067209468974202880, 1048576, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)]), (34574063725519059303061245073102898027905, 624439, 69116302731548480156366806427130145013760, 524288, 3, [], [(131071, 65536), (8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)]), (263781185201295933525045548390589055, 184633, 527315542080295411349234057824174080, 131072, 3, [], [(8191, 4096), (1951, 1024), (823, 512), (1031, 1024), (383, 256), (37, 32)]), (9194008053739997287784256834808044273610135, 12164, 18378101134883075270928881870273861816156160, 8192, 2, [], [(8191, 4096), (6121, 4096), (1951, 1024), (1031, 1024), (37, 32), (103, 64)]), (16009986092325464560025705, 1465, 31953697364583611797340160, 1024, 2, [], [(823, 512), (383, 256), (37, 32), (43, 32), (61, 32)]), (58106347834800010275783888635, 2929, 115966482567575444259612917760, 2048, 2, [], [(1951, 1024), (1531, 1024), (37, 32), (43, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece66
  · exact piece71
  · exact piece77
  · exact piece78
  · exact piece79
  · exact piece80
  · exact piece81
  · exact piece82
  · exact piece86
  · exact piece188
  · exact piece189

set_option maxHeartbeats 40000000 in
private theorem group192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 367 256 2 [547] [(37, 32), (43, 32), (61, 32), (103, 64)] 100986351400003829760 50791652815514355745 → False := by
  have piece43 : ∀ X, Inv P X 1741 1024 2 [] [(383, 256), (443, 256), (43, 32), (61, 32), (103, 64)] 17217768968295052958760960 8617768941555505224898405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece44 : ∀ X, Inv P X 148750 131072 3 [] [(9871, 8192), (8191, 4096), (3061, 2048), (37, 32), (43, 32), (61, 32)] 9091623091489023579132438452646099025920 4547920680331002914974744018192349410945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece45 : ∀ X, Inv P X 739603 524288 3 [] [(131071, 65536), (48991, 32768), (8191, 4096), (2467, 2048), (37, 32), (43, 32), (61, 32)] 4766628887390597194256187891460917966101544960 2384407431858901310889216714690152415112950265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece46 : ∀ X, Inv P X 222679 131072 3 [] [(48991, 32768), (8191, 4096), (2467, 2048), (37, 32), (43, 32), (61, 32)] 36366492365956094316529753810584396103680 18191723812734329568624766078615043870215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece47 : ∀ X, Inv P X 68041 65536 3 [] [(8191, 4096), (2467, 2048), (1531, 1024), (37, 32), (43, 32), (61, 32)] 742294504530455876807024694043607040 371327872726303393860602275491723865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece48 : ∀ X, Inv P X 16863 16384 2 [] [(16381, 8192), (3181, 2048), (1531, 1024), (617, 512), (61, 32)] 15678271717981947912965649557273412894720 7843185370991155622803365548372113084795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece49 : ∀ X, Inv P X 105025 65536 3 [] [(9871, 8192), (8191, 4096), (3181, 2048), (1531, 1024), (61, 32)] 9447924453663642399999810305787030405120 4726212245714773039050852898356701560345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece50 : ∀ X, Inv P X 1796 1024 2 [] [(1531, 1024), (617, 512), (37, 32), (43, 32), (61, 32)] 36714798271906569955143843840 18376020817053616781219200045 → False := by
    refine chunk_sound C [(4547920680331002914974744018192349410945, 148750, 9091623091489023579132438452646099025920, 131072, 3, [], [(9871, 8192), (8191, 4096), (3061, 2048), (37, 32), (43, 32), (61, 32)]), (2384407431858901310889216714690152415112950265, 739603, 4766628887390597194256187891460917966101544960, 524288, 3, [], [(131071, 65536), (48991, 32768), (8191, 4096), (2467, 2048), (37, 32), (43, 32), (61, 32)]), (18191723812734329568624766078615043870215, 222679, 36366492365956094316529753810584396103680, 131072, 3, [], [(48991, 32768), (8191, 4096), (2467, 2048), (37, 32), (43, 32), (61, 32)]), (371327872726303393860602275491723865, 68041, 742294504530455876807024694043607040, 65536, 3, [], [(8191, 4096), (2467, 2048), (1531, 1024), (37, 32), (43, 32), (61, 32)]), (7843185370991155622803365548372113084795, 16863, 15678271717981947912965649557273412894720, 16384, 2, [], [(16381, 8192), (3181, 2048), (1531, 1024), (617, 512), (61, 32)]), (4726212245714773039050852898356701560345, 105025, 9447924453663642399999810305787030405120, 65536, 3, [], [(9871, 8192), (8191, 4096), (3181, 2048), (1531, 1024), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece44
    · exact piece45
    · exact piece46
    · exact piece47
    · exact piece48
    · exact piece49
  have piece51 : ∀ X, Inv P X 122862 65536 3 [] [(8191, 4096), (4933, 4096), (6361, 4096), (383, 256), (61, 32)] 48396111125382299381425137969674919943864320 24209317103966920309554455541190829148248995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece52 : ∀ X, Inv P X 6609 4096 2 [] [(6361, 4096), (1951, 1024), (383, 256), (617, 512)] 947013204288094009850628675899228160 473830069216453482106160879250203245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece53 : ∀ X, Inv P X 733 512 2 [] [(487, 256), (617, 512), (37, 32), (43, 32)] 30455867800618754994339840 15261825046352938099901855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece54 : ∀ X, Inv P X 2919 2048 2 [] [(2297, 2048), (487, 256), (37, 32), (43, 32), (103, 64)] 43487430962840791597354844160 21761111582421464580756494065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece55 : ∀ X, Inv P X 32937 32768 3 [] [(15583, 8192), (1531, 1024), (37, 32), (43, 32), (103, 64)] 451805416083273930835451927592960 226019724918922772312717654497085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece56 : ∀ X, Inv P X 20392 16384 2 [] [(13183, 8192), (1531, 1024), (487, 256), (37, 32), (43, 32)] 382225526542728664279684176936960 191209525354948271026025594509085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece57 : ∀ X, Inv P X 1104811 1048576 3 [] [(524287, 262144), (8191, 4096), (1531, 1024), (487, 256), (37, 32), (43, 32), (103, 64)] 124518062514972660776927103849584394240 62287555414270965510742367154133250915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece58 : ∀ X, Inv P X 711115 524288 3 [] [(8191, 4096), (1531, 1024), (487, 256), (37, 32), (43, 32), (103, 64)] 237499356298394509843687255572480 118804310261881308349706109734045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece59 : ∀ X, Inv P X 8007 4096 2 [] [(1531, 1024), (487, 256), (37, 32), (43, 32), (103, 64)] 28991620641893861064903229440 14504249818322708869455024995 → False := by
    refine chunk_sound C [(226019724918922772312717654497085, 32937, 451805416083273930835451927592960, 32768, 3, [], [(15583, 8192), (1531, 1024), (37, 32), (43, 32), (103, 64)]), (191209525354948271026025594509085, 20392, 382225526542728664279684176936960, 16384, 2, [], [(13183, 8192), (1531, 1024), (487, 256), (37, 32), (43, 32)]), (62287555414270965510742367154133250915, 1104811, 124518062514972660776927103849584394240, 1048576, 3, [], [(524287, 262144), (8191, 4096), (1531, 1024), (487, 256), (37, 32), (43, 32), (103, 64)]), (118804310261881308349706109734045, 711115, 237499356298394509843687255572480, 524288, 3, [], [(8191, 4096), (1531, 1024), (487, 256), (37, 32), (43, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece55
    · exact piece56
    · exact piece57
    · exact piece58
  have piece60 : ∀ X, Inv P X 10281 8192 2 [] [(8191, 4096), (3181, 2048), (4943, 4096), (487, 256), (383, 256)] 2438834382121366277490207517436805120 1220144554925844987665598963175269685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece61 : ∀ X, Inv P X 76196 65536 3 [] [(8191, 4096), (6361, 4096), (5843, 4096), (383, 256), (103, 64)] 18340354206602758275121953907838224957440 9174490548173198807302919816467803761785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece62 : ∀ X, Inv P X 24110 16384 2 [] [(15583, 8192), (12721, 8192), (8191, 4096), (383, 256), (103, 64)] 622202629910400775402937326974714394422804480 311256474876806331709336984946042487756134285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece63 : ∀ X, Inv P X 10281 8192 2 [] [(8191, 4096), (6361, 4096), (487, 256), (383, 256), (103, 64)] 3138322075051806686365837424339189760 1570167815877665378624494235233236995 → False := by
    refine chunk_sound C [(311256474876806331709336984946042487756134285, 24110, 622202629910400775402937326974714394422804480, 16384, 2, [], [(15583, 8192), (12721, 8192), (8191, 4096), (383, 256), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece62
  have piece64 : ∀ X, Inv P X 5141 4096 2 [] [(3181, 2048), (487, 256), (383, 256), (103, 64)] 60216277338450565214439997440 30135871111746921563511714245 → False := by
    refine chunk_sound C [(9174490548173198807302919816467803761785, 76196, 18340354206602758275121953907838224957440, 65536, 3, [], [(8191, 4096), (6361, 4096), (5843, 4096), (383, 256), (103, 64)]), (1570167815877665378624494235233236995, 10281, 3138322075051806686365837424339189760, 8192, 2, [], [(8191, 4096), (6361, 4096), (487, 256), (383, 256), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece61
    · exact piece63
  have piece65 : ∀ X, Inv P X 5141 4096 2 [] [(487, 256), (383, 256), (37, 32), (43, 32), (103, 64)] 18924034361549517666385920 9473709874802553147913145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece191 : ∀ X, Inv P X 733 512 2 [] [(487, 256), (37, 32), (43, 32), (103, 64)] 49281339483201868922880 24735534921155491247815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  refine chunk_sound C [(8617768941555505224898405, 1741, 17217768968295052958760960, 1024, 2, [], [(383, 256), (443, 256), (43, 32), (61, 32), (103, 64)]), (18376020817053616781219200045, 1796, 36714798271906569955143843840, 1024, 2, [], [(1531, 1024), (617, 512), (37, 32), (43, 32), (61, 32)]), (24209317103966920309554455541190829148248995, 122862, 48396111125382299381425137969674919943864320, 65536, 3, [], [(8191, 4096), (4933, 4096), (6361, 4096), (383, 256), (61, 32)]), (473830069216453482106160879250203245, 6609, 947013204288094009850628675899228160, 4096, 2, [], [(6361, 4096), (1951, 1024), (383, 256), (617, 512)]), (15261825046352938099901855, 733, 30455867800618754994339840, 512, 2, [], [(487, 256), (617, 512), (37, 32), (43, 32)]), (21761111582421464580756494065, 2919, 43487430962840791597354844160, 2048, 2, [], [(2297, 2048), (487, 256), (37, 32), (43, 32), (103, 64)]), (14504249818322708869455024995, 8007, 28991620641893861064903229440, 4096, 2, [], [(1531, 1024), (487, 256), (37, 32), (43, 32), (103, 64)]), (1220144554925844987665598963175269685, 10281, 2438834382121366277490207517436805120, 8192, 2, [], [(8191, 4096), (3181, 2048), (4943, 4096), (487, 256), (383, 256)]), (30135871111746921563511714245, 5141, 60216277338450565214439997440, 4096, 2, [], [(3181, 2048), (487, 256), (383, 256), (103, 64)]), (9473709874802553147913145, 5141, 18924034361549517666385920, 4096, 2, [], [(487, 256), (383, 256), (37, 32), (43, 32), (103, 64)]), (19453203028341998250335, 733, 38778758937601470627840, 512, 2, [], [(383, 256), (37, 32), (43, 32), (61, 32), (103, 64)]), (24735534921155491247815, 733, 49281339483201868922880, 512, 2, [], [(487, 256), (37, 32), (43, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece43
  · exact piece50
  · exact piece51
  · exact piece52
  · exact piece53
  · exact piece54
  · exact piece59
  · exact piece60
  · exact piece64
  · exact piece65
  · exact group190 C
  · exact piece191

set_option maxHeartbeats 40000000 in
private theorem group208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 4944 4096 2 [] [(4831, 4096), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)] 7233343645905215035768018053365760 3619057408364465772250809924305645 → False := by
  have piece199 : ∀ X, Inv P X 836577 524288 3 [] [(524287, 262144), (131071, 65536), (154591, 131072), (16381, 8192), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)] 10312472970226036619950811186516960268714069115482176225280 5158610255263915528186345010133644164976590342127101887065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece200 : ∀ X, Inv P X 418289 262144 3 [] [(131071, 65536), (154591, 131072), (16381, 8192), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)] 19669481220676491966153738377603455102375162344898560 9839286984540748727674622888100685626339372027395495 → False := by
    refine chunk_sound C [(5158610255263915528186345010133644164976590342127101887065, 836577, 10312472970226036619950811186516960268714069115482176225280, 524288, 3, [], [(524287, 262144), (131071, 65536), (154591, 131072), (16381, 8192), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece199
  have piece201 : ∀ X, Inv P X 525947 524288 3 [] [(131071, 65536), (154591, 131072), (15583, 8192), (8191, 4096), (823, 512), (127, 64), (71, 64), (43, 32)] 18711341432244075863785853917505325620523411670302720 9359966368359592663656287678729807955268080965930285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece202 : ∀ X, Inv P X 500009 262144 3 [] [(262111, 131072), (154591, 131072), (15583, 8192), (823, 512), (127, 64), (71, 64), (43, 32)] 37418114665896295263737775741769072792409000242053120 18717718982666655420830032728517739949823164315988685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece203 : ∀ X, Inv P X 250005 131072 3 [] [(154591, 131072), (15583, 8192), (8191, 4096), (823, 512), (127, 64), (71, 64), (43, 32)] 142756205995514494810377913799326519931971829760 71411421049351822017504159415353571387019866835 → False := by
    refine chunk_sound C [(18717718982666655420830032728517739949823164315988685, 500009, 37418114665896295263737775741769072792409000242053120, 262144, 3, [], [(262111, 131072), (154591, 131072), (15583, 8192), (823, 512), (127, 64), (71, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece202
  have piece204 : ∀ X, Inv P X 1000017 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (15583, 8192), (4831, 4096), (823, 512), (127, 64), (71, 64), (43, 32)] 16633158638791404956045688421722242685535091398848502824960 8320404081445569619175940282086761231815791160981860714195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece205 : ∀ X, Inv P X 500009 262144 3 [] [(262111, 131072), (131071, 65536), (15583, 8192), (4831, 4096), (823, 512), (127, 64), (71, 64), (43, 32)] 31725232389052209770289780467457280512876684949585920 15869941618704201361422160538191412779290333655005485 → False := by
    refine chunk_sound C [(8320404081445569619175940282086761231815791160981860714195, 1000017, 16633158638791404956045688421722242685535091398848502824960, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (15583, 8192), (4831, 4096), (823, 512), (127, 64), (71, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece204
  have piece206 : ∀ X, Inv P X 250005 131072 3 [] [(131071, 65536), (15583, 8192), (8191, 4096), (4831, 4096), (823, 512), (127, 64), (71, 64), (43, 32)] 121036932261980412076859435918451961424416604160 60546644813472923156304621088742604390087915635 → False := by
    refine chunk_sound C [(15869941618704201361422160538191412779290333655005485, 500009, 31725232389052209770289780467457280512876684949585920, 262144, 3, [], [(262111, 131072), (131071, 65536), (15583, 8192), (4831, 4096), (823, 512), (127, 64), (71, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece205
  have piece207 : ∀ X, Inv P X 12474 8192 2 [] [(8191, 4096), (4831, 4096), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)] 59255551147255521573011603893172305920 29643699231913339140506384089987538195 → False := by
    refine chunk_sound C [(9839286984540748727674622888100685626339372027395495, 418289, 19669481220676491966153738377603455102375162344898560, 262144, 3, [], [(131071, 65536), (154591, 131072), (16381, 8192), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)]), (9359966368359592663656287678729807955268080965930285, 525947, 18711341432244075863785853917505325620523411670302720, 524288, 3, [], [(131071, 65536), (154591, 131072), (15583, 8192), (8191, 4096), (823, 512), (127, 64), (71, 64), (43, 32)]), (71411421049351822017504159415353571387019866835, 250005, 142756205995514494810377913799326519931971829760, 131072, 3, [], [(154591, 131072), (15583, 8192), (8191, 4096), (823, 512), (127, 64), (71, 64), (43, 32)]), (60546644813472923156304621088742604390087915635, 250005, 121036932261980412076859435918451961424416604160, 131072, 3, [], [(131071, 65536), (15583, 8192), (8191, 4096), (4831, 4096), (823, 512), (127, 64), (71, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece200
    · exact piece201
    · exact piece203
    · exact piece206
  refine chunk_sound C [(29643699231913339140506384089987538195, 12474, 59255551147255521573011603893172305920, 8192, 2, [], [(8191, 4096), (4831, 4096), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact piece207

set_option maxHeartbeats 40000000 in
private theorem group211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 31 16 1 [31, 43, 61, 103, 137, 547] [(19, 16), (43, 32), (61, 32), (103, 64)] 2657535563157995520 1372747373392279885 → False := by
  have piece0 : ∀ X, Inv P X 89031 65536 3 [] [(8191, 4096), (3547, 2048), (257, 256), (61, 32), (103, 64)] 672463796449015413657704217968640 336393196007005630945345889030035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece1 : ∀ X, Inv P X 32715 16384 2 [] [(8191, 4096), (4111, 4096), (887, 512), (61, 32), (103, 64)] 779360521701902869492807143260160 389882274819509486556615999380455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece2 : ∀ X, Inv P X 5458 4096 2 [] [(4111, 4096), (887, 512), (61, 32), (103, 64)] 95136782434314315123633684480 47598861533330421994459284505 → False := by
    refine chunk_sound C [(389882274819509486556615999380455, 32715, 779360521701902869492807143260160, 16384, 2, [], [(8191, 4096), (4111, 4096), (887, 512), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece1
  have piece3 : ∀ X, Inv P X 1675182 1048576 3 [] [(1048447, 524288), (524287, 262144), (315967, 262144), (131071, 65536), (257, 256), (37, 32), (61, 32)] 19770628207966948304174642530956783334439356778969825280 9889840041606504793345850779381342309482180170357517745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece4 : ∀ X, Inv P X 301979 262144 3 [] [(131071, 65536), (8191, 4096), (4937, 4096), (257, 256), (37, 32), (61, 32)] 113831000952677540600765804482438103040 56941902062790940401998094040324201615 → False := by
    refine chunk_sound C [(9889840041606504793345850779381342309482180170357517745, 1675182, 19770628207966948304174642530956783334439356778969825280, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (315967, 262144), (131071, 65536), (257, 256), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece3
  have piece5 : ∀ X, Inv P X 13156 8192 2 [] [(8191, 4096), (7103, 4096), (823, 512), (257, 256), (61, 32)] 1249402859693322888058507949506560 625034578987046646023409176107735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece6 : ∀ X, Inv P X 2951 2048 2 [] [(823, 512), (257, 256), (37, 32), (61, 32)] 21468890416829614176337920 10742993278662256897980695 → False := by
    refine chunk_sound C [(56941902062790940401998094040324201615, 301979, 113831000952677540600765804482438103040, 262144, 3, [], [(131071, 65536), (8191, 4096), (4937, 4096), (257, 256), (37, 32), (61, 32)]), (625034578987046646023409176107735, 13156, 1249402859693322888058507949506560, 8192, 2, [], [(8191, 4096), (7103, 4096), (823, 512), (257, 256), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece4
    · exact piece5
  have piece7 : ∀ X, Inv P X 644 512 2 [] [(257, 256), (37, 32), (61, 32), (103, 64)] 26054478661200988078080 13053454773587189426465 → False := by
    refine chunk_sound C [(336393196007005630945345889030035, 89031, 672463796449015413657704217968640, 65536, 3, [], [(8191, 4096), (3547, 2048), (257, 256), (61, 32), (103, 64)]), (47598861533330421994459284505, 5458, 95136782434314315123633684480, 4096, 2, [], [(4111, 4096), (887, 512), (61, 32), (103, 64)]), (10742993278662256897980695, 2951, 21468890416829614176337920, 2048, 2, [], [(823, 512), (257, 256), (37, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece0
    · exact piece2
    · exact piece6
  have piece193 : ∀ X, Inv P X 13958 8192 2 [] [(13183, 8192), (283, 256), (127, 64), (151, 128), (43, 32), (61, 32)] 13938969679168121472682913955840 6973171170650177332657771208255 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece194 : ∀ X, Inv P X 1032205 524288 3 [] [(524287, 262144), (131071, 65536), (71881, 65536), (8191, 4096), (151, 128), (43, 32), (61, 32), (103, 64)] 42783215160963254781713005191467282452017315840 21401430951367285084721026537005682584909461495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece195 : ∀ X, Inv P X 258052 131072 3 [] [(131071, 65536), (71881, 65536), (8191, 4096), (151, 128), (43, 32), (61, 32), (103, 64)] 81602506944586286128450403578695835975680 40820067923422257436711241241926049253385 → False := by
    refine chunk_sound C [(21401430951367285084721026537005682584909461495, 1032205, 42783215160963254781713005191467282452017315840, 524288, 3, [], [(524287, 262144), (131071, 65536), (71881, 65536), (8191, 4096), (151, 128), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece194
  have piece196 : ∀ X, Inv P X 314753 262144 3 [] [(210943, 131072), (294751, 262144), (262111, 131072), (131071, 65536), (283, 256), (127, 64), (43, 32)] 18500956875751185985138188198681453112231988759101440 9254762228700685882722898241677014645191633905491455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece197 : ∀ X, Inv P X 157377 131072 3 [] [(131071, 65536), (8191, 4096), (283, 256), (127, 64), (151, 128), (43, 32), (61, 32), (103, 64)] 1135228665654632399327375470614282240 567883973837624093108209975402763585 → False := by
    refine chunk_sound C [(9254762228700685882722898241677014645191633905491455, 314753, 18500956875751185985138188198681453112231988759101440, 262144, 3, [], [(210943, 131072), (294751, 262144), (262111, 131072), (131071, 65536), (283, 256), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact piece196
  have piece198 : ∀ X, Inv P X 39345 32768 3 [] [(8191, 4096), (283, 256), (127, 64), (151, 128), (43, 32), (61, 32), (103, 64)] 8661107373463687128657344593920 4332643939831267733581112339135 → False := by
    refine chunk_sound C [(40820067923422257436711241241926049253385, 258052, 81602506944586286128450403578695835975680, 131072, 3, [], [(131071, 65536), (71881, 65536), (8191, 4096), (151, 128), (43, 32), (61, 32), (103, 64)]), (567883973837624093108209975402763585, 157377, 1135228665654632399327375470614282240, 131072, 3, [], [(131071, 65536), (8191, 4096), (283, 256), (127, 64), (151, 128), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact piece195
    · exact piece197
  have piece209 : ∀ X, Inv P X 4887 4096 2 [] [(823, 512), (487, 256), (127, 64), (151, 128), (71, 64), (43, 32)] 1496966814136013045481791815680 749132148284923571155208015795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have piece210 : ∀ X, Inv P X 121 64 1 [137, 547] [(19, 16), (43, 32), (61, 32), (103, 64)] 2657535563157995520 1372747373392279885 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  refine chunk_sound C [(13053454773587189426465, 644, 26054478661200988078080, 512, 2, [], [(257, 256), (37, 32), (61, 32), (103, 64)]), (9701205687763241947295, 4657, 19389379468800735313920, 4096, 2, [], [(191, 128), (37, 32), (43, 32), (61, 32), (103, 64)]), (50791652815514355745, 367, 100986351400003829760, 256, 2, [547], [(37, 32), (43, 32), (61, 32), (103, 64)]), (6973171170650177332657771208255, 13958, 13938969679168121472682913955840, 8192, 2, [], [(13183, 8192), (283, 256), (127, 64), (151, 128), (43, 32), (61, 32)]), (4332643939831267733581112339135, 39345, 8661107373463687128657344593920, 32768, 3, [], [(8191, 4096), (283, 256), (127, 64), (151, 128), (43, 32), (61, 32), (103, 64)]), (3619057408364465772250809924305645, 4944, 7233343645905215035768018053365760, 4096, 2, [], [(4831, 4096), (823, 512), (487, 256), (127, 64), (71, 64), (43, 32)]), (749132148284923571155208015795, 4887, 1496966814136013045481791815680, 4096, 2, [], [(823, 512), (487, 256), (127, 64), (151, 128), (71, 64), (43, 32)]), (1372747373392279885, 121, 2657535563157995520, 64, 1, [137, 547], [(19, 16), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact piece7
  · exact group42 C
  · exact group192 C
  · exact piece193
  · exact piece198
  · exact group208 C
  · exact piece209
  · exact piece210

set_option maxHeartbeats 40000000 in
private theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 8 1 [13, 23, 31, 43, 61, 103, 137, 547] [(5, 4), (43, 32), (61, 32), (103, 64)] 132876778157899776 72249861757488415 → False := by
  refine chunk_sound C [(1372747373392279885, 31, 2657535563157995520, 16, 1, [31, 43, 61, 103, 137, 547], [(19, 16), (43, 32), (61, 32), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact group211 C

theorem excluded {m : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hbad : ∀ p ∈ P, isBad p = false)
    (hmust : ∀ y, isMust y = true → y ∈ P)
    (hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p))
    (hodd : Odd m) (hm256 : 256 ≤ m)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P) (h103 : 103 ∈ P) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, S7, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hdiv : 547 ∣ 1 + 3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have h137 := S1 137 (by norm_num) (by decide) (hn3 (by decide)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by decide) (hn3 (by decide)) 137 h137 (by decide)
  have closed := S8 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have hj := three_dvd_two_pow_add_one (Nat.odd_iff.mp hodd)
  have hled : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1) := by
    intro h
    have hprod := Nat.mul_dvd_mul hj h
    have h8 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) := by
      convert Nat.dvd_mul_right_of_dvd hprod (1 + 3 ^ 7) using 1 <;> ring
    rw [E, show 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p) = 3 ^ 7 * (2 ^ (m + 1) * (∏ p ∈ P, p)) by ring] at h8
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3 ^ 7) h8
    rcases Nat.prime_three.dvd_mul.mp hh with htwo | hsup
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow htwo)
    obtain ⟨p, hpP, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hsup
    exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hpP).1).mp hd).symm ▸ hpP)
  have C : Ctx P m := {
    hP := hp, hz := h3P, hbad := hbad, hmust := hmust, hmust_kill := hmust_kill, E := E,
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz),
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz),
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz),
    hc547 := closed, led := hled, hm := hm256
  }
  have h31 := S1 31 (by norm_num) (by decide) (hn3 (by decide)) 61 h61 (by decide)
  have h13 := S1 13 (by norm_num) (by decide) (hn3 (by decide)) 103 h103 (by decide)
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he h_47 h_61 h_43 h_103 h_6143
  let b := ∑ x ∈ R, (x + 1).factorization 2
  change Odd (b + 13) at ho
  change (2 ^ (b + 13) + 1) * (∏ x ∈ R, (x + 1)) = 2 ^ b * 10395 * (∏ x ∈ R, x) at he
  change b + 13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5, 7, 11, 23, 137, 547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine Finset.disjoint_left.mpr fun x hx h => (hR x h).2 ?_
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hd | hr
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ Finset.mem_insert_self 2 _)⟩
  have h3P : 3 ∉ P := fun h => (Finset.mem_union.mp h).elim (by decide) fun hr => (hR 3 hr).2 (by decide)
  have E : (2 ^ (b + 13) + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (b + 13 + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    simp only [P, Finset.prod_union dis]
    calc
      _ = ((2 ^ (b + 13) + 1) * (∏ p ∈ R, (p + 1))) * ((1 + 3 ^ 7) * ∏ p ∈ D, (p + 1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D, (p + 1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D, p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hbad : ∀ p ∈ P, isBad p = false := by
    intro p hpP
    rcases Finset.mem_union.mp hpP with hpD | hpR
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpD
      rcases hpD with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hne17 : p ≠ 17 := fun h => (hR p hpR).2 (by rw [h]; decide)
      have hne47 : p ≠ 47 := fun h => h_47 (h ▸ hpR)
      have hne6143 : p ≠ 6143 := fun h => h_6143 (h ▸ hpR)
      unfold isBad
      rw [beq_false_iff.mpr hne17, beq_false_iff.mpr hne47]
      rw [beq_false_iff.mpr hne6143]
      rfl
  have hmust : ∀ y, isMust y = true → y ∈ P := by
    intro y hy
    unfold isMust at hy
    simp only [Bool.or_eq_true] at hy
    rcases hy with h0 | h1
    · rw [Nat.eq_of_beq_eq_true h0]; exact Finset.mem_union_right _ h_61
    · rw [Nat.eq_of_beq_eq_true h1]; exact Finset.mem_union_right _ h_43
  have hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False := by
    intro N Pi X hPi hcl hm
    unfold mustKill at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.blt_eq] at hm
    rcases hm with h0 | h1
    · have hmem : 61 ∈ X := hcl 61 (Finset.mem_union_right _ h_61) h0.1
      exact h0.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
    · have hmem : 43 ∈ X := hcl 43 (Finset.mem_union_right _ h_43) h1.1
      exact h1.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
  exact excluded hp h3P hbad hmust hmust_kill E ho (by omega)
    (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide))
    (Finset.mem_union_right _ h_43) (Finset.mem_union_right _ h_61) (Finset.mem_union_right _ h_103)

end OMA.Forced6143Branch2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := OMA.Forced6143Branch2.result
