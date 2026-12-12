import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# The 2223 residual bound

We follow @Stefan2git's #112276 and use @adammcarter's path bound. Each
state keeps the exact reciprocal deficit a/b, the unused primes H and the
remaining 3-adic allowance j (initially 2223 = 3² · 13 · 19).

A root p accounts for the entire path above it. If each possible successor
q has q+1 ≥ k*p, its loss in the reciprocal product is at most
(k+2)/(k*(p+1)). Small cofactors are tested by gcd, and once j = 0 any odd
prime in a cofactor is at least 13. A root of shift n = p+1 that is not a
power of two uses one of at most H.length+j credits, each worth 2/u.
Thus it suffices to enumerate the *excess* over that credit up to u.
The large power-of-two shifts cost at most 4/u by geometric summation.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace Capacity2223

private def M : ℕ := 10^23
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  let d := Nat.gcd p m
  d == 1 || d == p

private def test (p : ℕ) : Bool :=
  screen 50855906569408422462118418558507267698981163297642000875140101339920847437132004015055260952494438770366644248466649819043813002675532398505110056284898681764145 p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  (Nat.ble 548 p || !([3,5,7,11,13,17,19,23,43,137,257,547].contains p)) &&
  test p &&
  screen 104981460772576075905541856956420861992661267744387379378364518309630874261191696953078462628481724164360413372182134271207244073564654154742817710837980659385548773081898918047981737563370967362311194739542205520332893347956660771426232952558531032069273591404519989984192502755563009527568359213968024601617328278050167722292716677197917101370916479412237331773072684614456234452965665745331919894684598289285268202570994929238350079294532004553009812585097072263739488486261836153523416526834627389928724731307554958210955898407684465963521273073535704488328703817805166572226000696917752745172194086921208115124763202845998745129646086932528822768899699590143120763993963775771730029411551669131560284079082362216765452150557566227671466138907065958619371901142892064705590809207494455253652720635150165652599263930811292621489535121704100815007715924201420339432794206201536748816837069306763706817956356991733952207003902114724276786910583405200009398273045451940119583932111489613788904653357111351372421411937503725039668056131441005192811089763109954652237239957189314458673400646720841545468175440868009754379844572959692036497495998041890991754265270631505703418962303854070494820687997885417152431864614631429829647876525931833533532827454074327003177217834017808109888646668840106765435708289671853162724701720948408307382218441044035641763543172458639677169549436867425452663708310913907321209821867027562012163739196654693865308450699730061810707951027127285620961127857662885624658598023387635187735630693832512253961936045220782804799351132841787111821875875012595201255993343262751849362866852471887932013967536989136046573441992830152901901081269024153735503042703191744966449280870092258444238624624433700856324350642146547576569439791381955045566525188994721408198761221604398273248891347270439217296394405742675170360626340865610593320099638543156883144457553822160219374786253730055960265957545866822315211911252584408786282379913986086091424808761029012224385563800306265760583334911731226293479871710947894827712447961530024390698042780648926737784782303722762534601596250457231027860085250923700003835703983595443046860162477277271793241903354929661892701893045815855633989346054070007226467828179801776605890612362392157545082486396019601570248320586574942294752244942642374706876945424742509501095835759289015812337649637850811263661860933508410542292234194859364441191944532788814781072731742881679966634441868714145325027495576474261670221380029044186144461862923581467384078927566637212650165457447331345851760963921378968764407992722487520540967388315517904617607381517670098597260243652824140063253559890095060414777858392567705961479275814143824499061774408205479958733552293465303249463920639673367433133889375496737839297765650739853661594998266672047101933951107131807368463235684767690372155079761507437369699759520214608191861536479810289752185699715832768255538133506932513482894465486063526293737222099568382539723845171961731533298335490495151144207355959520229443547105644641747063713447046250424276928996493147225676659504028750018145257486236423408330562366601844530885570422347580014315150522784016325583636853556036110841576280299059488365672048579635234453531578051934790605743175103350008668538319196919772496801728993896492257901146950436876551023485914717436999051609331320539079231941272212475330128730789895143122682065598552664358314807159660319073232535859373942587100006792087064921573702872861602188793745769429254539564517103666376131799508820419288055821321654937609648755450322674109253927127877342894240622822882608319796865338491097130177886595489513321113350603137667162423960581784150838298937063524729822787828423784929381344976279017527959002768864298585887397319669828668729912912390815478386310576762578469966762253890280467948106677573008432697659856637622182150052068331673908184765314607265119069423507477249895301073768062872572313030058734047904523167225194942442231728068119984213124047058786712673760325014407879258422151154483397387134050339224058075143196671393864493361296566892141337808586098613221284068622396419103733387976925412046386483594988126720707740262713090603855169585474772316536242574948067771449129617939394853076643249339977908513828244219917564880022771928766281413299031322000670232246647825591301914025243312479232725593073830474583582329417268226873691486438765361561333053435211820012544133371309374620852322940754626759070484345278672390968729523563598564586329785105091685088502892363697307813743038439482134029078741114724373984473707995373488508864285941591045288054279049270138964590756508498114885437427193048599588162009799237254448542075337079210497521648615879665565213264236896511860574183922109987781062075421855941889793086815605105889880291599689989751958587846004333601145633605589035108153794417836907579688408515742530299123291296387146514100193463555881486681997917322196377014369435616947965618717986397822928644523186854262745839430983410413982189035310713041241540031828752233485554176797580599147880991606092660846586923404334416325520773831834287769784230549604999865350729403228418220876331361024888972725830803532471984162485592704786984621243696279356571000772844700038929309018040973841276683853544560202482419733289185124355404004299235238077479984709646890725635085007203793531402695768036322350859149523345026708549928668789829266258173042962415627716095394701847130535713256464579133807819297162892018422222055952045386204745260728619630695405758461477257018924099711010422782144164197960109938581570234029980860468676023934720133020484453989097830491528009897938267822278649946751237856857664336815077524577935200111343865674182220053848658167937524844875175088953669693136297708304968088313534921566273125745692981206521599368655962762331566899147212173353188549253954581816304955766147670327941551679435221947589735781218497658158813797323962203362248554045826070422415965739510115852401910291610503597110135385386835421345966715425082448804787403371062128909051282498529552378926420196139501304330935026252572338338511761339622470650583837899199083541626662794614661727533520773374945019411219790929211556539796925286172521385084293842236707704735821810918445002700829886773425818956784584625723225042288780327746724583320103879659329350662471976718531577325496746713744392018782039050230792486510527766053302626642314666840172294101401521140322506863745294108950828414594423042794605798598327879923901696576801390157307103378956061142125706621988147762249676668576269905670429178220152859377644281363581991737452481179917513786522618141041169807313444529177886523869749471456867545688742351580323248425021423054975501809352048964579415587133893412998900152934112587006592714348944820182483854155256044435572228447170168552320680839118299502811153705551856942797183469816489724373484889858520179448175427186812279491530695981385661502689200148056076373507909475453992933543199971028667692351309128969907432697596901174099521689408277358335362845301223672986868476173953090121562478775157063597953544156668104856594503589691314185621565103847648893659804574303755576284575633590823544465962433087965378012944483767003361321736464489948894948544922692611245843277256353963385606699971978406638538172184690453436115128521737488830581798617517729695905520409501946244250372428521736745235691365986783208569609475550886132648828894266617529949487621083744125185958309267126609649372173496288665898881053309236776345107044914709131282211858934329263108267426394207314101398518407063253469787338734614110948588213044645174131848452459051757179346707923292518671152944790528856313668251832862945100773480749317049410534562645527314873191754244477109591008719085850397622394583684429842704578872013855445546550144701410129558288362518123090238636195116494351942328649639776077813066225718464488030899398907037675706228775872037418847539947683154427622436346891693464179062552490436635767576261899821807368172401532835715493596865613009853790407074714293737108506054744217214307954710638645758104641479951991632120086667680032253414176099941923090360683189517786587778596740332020389384531892163908359387047938568231060460637330908279837363454297288211809045077940182600121794535468433124221447440890630159997358053245177007119229456706134593517145286286183201604633882226648194121610666365992961852667924420247659734266440523381912970438155741441591417599487672772513005866336598453018297194386499136316845589590435356598202250950293953871971993867422806776199975496629607248097260961604347918808957657430151696820177218181619942055063167634992985084792625754297562015138448592594419967325182930784952869918741966504185613921872829008175465871858244421494889369088246559514152477777436012441914649720430182681229257910619476433835297289494172201409004682330215489117934227851263377146518595091599960819923190351205275145605701117830010340002780396517455409407374267420887062752874098865125159145820853093836090601868769070042985262966651302692165059083558188659950502824329994723000574054587108549725628906984891626669970294071260754433809056413936297215674251167573562753812530064820789908243044938354197599620104059796616298287361067290799367292922641232345124666687745579693014964857577329316518037716492870670943958892335310381488470776705923032723740590180314670204657992924951165562992639532820829467249720017874312438385481598608383809872160088774746268577766731705937737077862405358973406678374302893520172962080696465264449769395152111501029515794081746406600638737546781238613728317280188767972968715751025889259649439431659253363872551355932033258340818504758601865200363947870055493323161441714390105617891140464394306332454758623577943354562017950734709344555206540750704524969531668217158931456295991191218962233821631506066703842321096584049803562935181520952963494996311436535309417117659836048278493577649302572892658834877383384914732219623101193035949850784185744135887172290005606704464095697095025772071171846624965775212285245300578933833096014635506185992335648089917935237596905229757265488735414160131802083592308588050820836356001142018043007670012102354765200428385703582279408774372075740485983800846852412465795880633087980616924409046280384464276823464756636710443797358280200227028601277181729720425418144995993293448147770501963690975558880210440218017161252060114761436524714512103955029394768201015266363897973081189073125052141020148431547508360598401704796550034523227699276112477529565568595284372784385031689475507017562620780489680961348958815912760564108762205641020503454270419288776952084703853196497575768465819115554828802915316389437610614283061201019246005298970221186864967143880058698424018719044991938886972702606013882966969444010257830324379008183813169658433773301020770890621373389910946409259904968087702623913585353624154816550377839422902404262037194529412324917402098568371969610498393778131989770856698968961911023841623561966959864038423068636606200152320185581084102319752263902464545516675673035653369826938969545078416592602647443974364238765639434130364585437562114786618452489524638153410692868227081433444184444234730230040049225429694814675355220454919358028258200419075579263761478170397819172139334842218507680840605422935126054263465477862518351332103405902377472359904609974064173489423372233595004084399661638185748160248895187038059220036800067937726415830372832788593953626736881119079550554713767761636713799072402420142748603227131115284991195473710354778650820958222989515392428526037598612431037623492040515949571987009275868697690191687575633640715027926745556862299089322277626195300506172229066375194931201458544625410867069126359469919288668611039991531298041944996657276118875929861514706750143178269798491960847603446475632675402588170084750329382600491328991802139317748812920068970694796269448105254650887138805800058461919147997043893489915326133477975450321195620824160835146631516236304702766341830381427933895830640014883468420437797548332939848146917188300857433652405076172699603445305346878574180630426983920068811853700126713680211928869496431607337180445787566355101553590128937180652771603232531127688450219421912266616077288078512444848784431065806834718348961212621621428684459359903242666542823159389709371619872333633696347143898464882369323526914533358237595173247173310531914625201012458880208661117704028064512992033406044036008406076212876358419938517218739752525840831546417 p &&
  screen 411120346749725141500761839257431629323280752777154353120022982388350103008595483978392058618512043807514883582794339924087365015752869911206873684309579655016902752437414669853368635353340696071999065707911920142684973086106120339386154323969969575608738408044577237576270750314117559553902692700159619234632487420232217548564547497252732881674397600441950864899652332224423837907419292516126490793870620805252056223285946433103410087154951744886057811704439094678216567078271911903414748208976259385820504123095212416493839304193846093898979089560408146078366784337058395161933427532723542312412868631517339415873619093810120159924698305301954766700441255122564981346235133262858149362935787037535569809538696897518239441157408755703498617102656928164778178989917495662494528371901376494468356853905824258321508973633324963219058223925169397268423443495145028202772657811098812232354888974021641357385495995301178667390393751561264734396204669440861062758220831202758230998775700292695386787038997758148736912016247240372713258225996040872854865334515456383865823385148543038142658124050846473282690826879526734439152030859960633513072757605833597525882002172330499812207365694332552640249746880973343221475886757699240080970597194221221782225815294187640507164737201309715156987198745284731106000346645397511645798776551909587383515 p &&
  screen 74530668362229690758697467442846351290794608013988058900965305095379579240030306947467710714409007329235871931178578208581744465 p &&
  screen 55153471 p &&
  screen 199 p

private def mult (j p : ℕ) : ℕ :=
  cond (test (2*p-1)) 2 <| cond (test (4*p-1)) 4 <| cond (j == 0)
    (cond (test (8*p-1)) 8 (cond (test (16*p-1)) 16 26)) 6

private def fee (j u n : ℕ) : ℕ :=
  let k := mult j (n-1)
  (k+2)*M/(k*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def seeds (j u : ℕ) : List ℕ → List ℕ
  | [] => if j = 0 then [1] else if j = 1 then [1,3] else if j = 2 then [1,3,9] else [1,3,9,27]
  | h :: t =>
    let l := seeds j u t
    l ++ (l.filter (fun v => Nat.ble (h*v) u)).map (h * ·)

private def dyads (u : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    forceNat n fun n => cond (Nat.ble n u)
      (cond (keep (n-1))
        (n :: dyads u k (2*n)) (dyads u k (2*n))) []

private def roots (j lo u : ℕ) (H : List ℕ) :=
  (seeds j u H).flatMap fun v => dyads u 68 ((2*v) <<< (if 2*v ≤ lo then Nat.log2 (lo / (2*v)) + 1 else 0))

private def costAux (j u x : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: l => cond (Nat.ble x n) (fee j u n + costAux j u x l) (costAux j u x l)

private def cost (j u : ℕ) (l : List ℕ) (x : ℕ) : ℕ := costAux j u x l

private def tail (j u : ℕ) (H : List ℕ) : ℕ := 2 + (2*(H.length+j) + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then 0 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

-- Entries record b, a, the minimum prime, the remaining ternary budget, and H.
-- Compare all five fields when reusing an already certified subtree.
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    forceNat (64*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    decide (j ≤ 2 ∧ 0 < u ∧ u < 2^68 ∧ t < g) && l.all fun n =>
      decide (t + cost j u l n < g) ||
      cuts.contains (b*(n-1), a*n-b, n, left j n, nextH H n) ||
      scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))

private lemma cost_eq (j u : ℕ) (l : List ℕ) (x : ℕ) :
    cost j u l x = ((l.filter (fun n => x ≤ n)).map fun n => fee j u n).sum := by
  unfold cost
  induction l with
  | nil => rfl
  | cons n l ih =>
    by_cases le : x ≤ n
    · simp [costAux,Nat.ble_eq.mpr le,le,ih]
    · have nl : Nat.ble x n = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le)
      simp [costAux,nl,le,ih]

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma seed_mem {u j v : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h) (hv : v ≤ u)
    (dv : v ∣ 3^j * H.prod) : v ∈ seeds j u H := by
  induction H generalizing v with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    interval_cases j <;> interval_cases i <;> simp [seeds,pow_two]
  | cons h t ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ t, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * t.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    simp only [seeds,List.mem_append]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have hw : w ≤ u := le_trans (Nat.le_mul_of_pos_left w ph.pos) hv
      exact Or.inr (List.mem_map.mpr ⟨w,List.mem_filter.mpr
        ⟨ih tg hw (Nat.dvd_of_mul_dvd_mul_left ph.pos dv'),Nat.ble_eq.mpr hv⟩,rfl⟩)
    · exact Or.inl (ih tg hv ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv'))

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {u j n : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h) (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) (le : n ≤ u) :
    ∃ v ∈ seeds j u H, ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ 3^j * H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    rcases supp.2 p hp (dvd_trans pi dv) with rfl | rfl | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · have small := ((hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_trans hi dv)).trans supp.1
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨v,seed_mem cap good (le_trans (Nat.le_of_dvd hn dv) le) seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma dyad_mem {u n v i k : ℕ} (h : n = 2^i * v) (le : n ≤ u)
    (pass : keep (n-1) = true) (fuel : i < k) : n ∈ dyads u k v := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    have vu : v ≤ u := le_trans (Nat.le_mul_of_pos_left v (by positivity : 0 < 2^i)) (h ▸ le)
    rw [dyads, forceNat_eq, Nat.ble_eq.mpr vu, cond_true]
    cases i with
    | zero => simp only [pow_zero,one_mul] at h; subst v; simp [pass]
    | succ j =>
      rw [pow_succ,mul_assoc] at h
      have mem := ih h (by omega)
      cases (keep (v-1)) <;> simp [mem]

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : p ≠ 3) (out : p ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ)) (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (bound : u < 2^68) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part cap good (by omega) even supp le
  let r := if 2*v ≤ lo then (lo / (2*v)).log2 + 1 else 0
  have rv : r ≤ i := by
    have pos : 0 < 2*v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
    unfold r
    split
    next lt0 =>
      have z : lo / (2*v) ≠ 0 := (Nat.div_pos lt0 pos).ne'
      have small := (Nat.div_lt_iff_lt_mul pos).mpr (lt.trans_eq e)
      exact (Nat.log2_lt z).mpr small
    next => exact Nat.zero_le _
  have rep : p+1 = 2^(i-r) * ((2*v) <<< r) := by
    rw [Nat.shiftLeft_eq,mul_comm (2*v),← mul_assoc,← pow_add,Nat.sub_add_cancel rv,e]
  refine List.mem_flatMap.mpr ⟨v,hv,dyad_mem rep le ?_ ?_⟩
  · simp at out
    simp [keep,test,forceNat_eq,screen_ok _ hp,p3]
    tauto
  · have h : 2^i ∣ p+1 := e ▸ dvd_mul_right _ _
    by_contra! bad
    exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) (show 68 ≤ i by omega)).trans
      ((Nat.le_of_dvd (by omega) h).trans le))

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  high : ∀ h, h ∈ P ∨ h ∈ H → 11 < h
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {j lo a b : ℕ} {H : List ℕ} {P : Finset ℕ}

private lemma State.even (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State (left j (p+1)) (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · have := s.cap
    unfold left
    split_ifs <;> omega
  · have t := s.ternary
    rw [← add_sum_erase P _ hp] at t
    have := s.cap
    unfold left
    split_ifs with many nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero many
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3^2 ∣ p+1 := Nat.dvd_of_mod_eq_zero nine
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero three
      have ge := (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega : p+1 ≠ 0) div
      omega
    · omega
  · intro h hh
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨?_,ns⟩)
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · intro h hh
    apply s.high
    rcases hh with x | y
    · exact Or.inl (mem_of_mem_erase x)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at y
      rcases y with rfl | ⟨mem,_⟩
      · exact Or.inl hp
      · exact Or.inr mem
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported j H (p+1) := by
  refine ⟨(single_le_sum (f := fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans s.ternary,?_⟩
  intro c pc d
  rcases s.support p hp c pc d with h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩)

private lemma mult_ge (j p : ℕ) : 2 ≤ mult j p := by
  simp only [mult,cond_eq_ite]
  split_ifs <;> decide

private lemma State.successor (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : mult j c * c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  rw [eq,mul_right_comm]
  apply Nat.mul_le_mul_right
  have live : test (2*v*c-1) = true := by
    rw [mul_right_comm,← eq,Nat.add_sub_cancel]
    simp [test,screen_ok _ (s.simple p hp).1]
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  have rule : j = 0 → v < 13 → v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8 := by
    intro z small
    have miss (t : ℕ) (pr : t.Prime) (lt : 2 < t) (le : t ≤ 11) : ¬t ∣ v := by
      intro dv
      have dp : t ∣ p+1 := eq.symm ▸ dvd_mul_of_dvd_right dv _
      rcases s.support p hp t pr dp with rfl | rfl | ⟨h,_⟩
      · omega
      · have := (single_le_sum (f := fun x : ℕ => (x+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans s.ternary
        have := pr.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
        omega
      · have := s.high t h; omega
    have h3 := miss 3 (by decide) (by decide) (by decide)
    have h5 := miss 5 (by decide) (by decide) (by decide)
    have h7 := miss 7 (by decide) (by decide) (by decide)
    have h11 := miss 11 (by decide) (by decide) (by decide)
    omega
  by_cases h : v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8
  · rcases h with rfl|rfl|rfl|rfl <;> norm_num at live <;>
      simp only [mult,cond_eq_ite,live] <;> split_ifs <;> omega
  · simp only [mult,cond_eq_ite,beq_iff_eq]
    split_ifs <;> omega

private def loss (j n : ℕ) : ℚ :=
  let k : ℚ := mult j (n-1)
  (k+2)/(k*n)

private def weight (j p : ℕ) : ℚ := (1 - loss j (p+1))⁻¹

private lemma le_W (j n : ℕ) (hn : 0 < n) : loss j n ≤ W n := by
  have big : (2 : ℚ) ≤ mult j (n-1) := by exact_mod_cast mult_ge _ _
  have kp : (0 : ℚ) < mult j (n-1) := by linarith
  simp only [loss,W]
  field_simp
  linarith

private lemma weight_pos (j p : ℕ) (hp : 2 ≤ p) : 0 < 1 - loss j (p+1) := by
  have small := le_W j (p+1) (by omega)
  have h : W (p+1) < 1 := by
    rw [W,div_lt_one (by positivity)]
    exact_mod_cast show 2 < p+1 by omega
  linarith

private lemma le_weight (j p : ℕ) (hp : 2 ≤ p) : A p ≤ weight j p := by
  have pos : 0 < p := by omega
  rw [weight,le_inv_comm₀ (by unfold A; positivity) (weight_pos j p hp)]
  have eq : (A p)⁻¹ = 1 - 1 / ((p : ℚ)+1) := by unfold A; field_simp; ring
  rw [eq]
  have kp : (0 : ℚ) < mult j p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply sub_le_sub_left
  field_simp
  linarith

private lemma weight_step {p c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c) (step : mult j c * c ≤ p+1) :
    A c * weight j p ≤ weight j c := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have kp : (0 : ℚ) < mult j c := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  rw [weight,weight,← div_eq_mul_inv,div_le_iff₀ (weight_pos j p hp),inv_mul_eq_div,
    le_div_iff₀ (weight_pos j c hc)]
  have eq : A c * (1 - loss j (c+1)) = 1 - 2 / ((mult j c : ℚ) * c) := by
    simp only [A,loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq]
  refine sub_le_sub_left ((le_W j (p+1) (by omega)).trans ?_) _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast step)

private lemma path_loss (j : ℕ) (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, loss j (q+1)) ≤ (∏ q ∈ Q, weight j q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp := high p (mem_insert_self p Q)
    have eq : (weight j p)⁻¹ = 1 - loss j (p+1) := inv_inv _
    have pos := (weight_pos j p hp).le
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, loss j (q+1) := sum_nonneg (fun _ _ => by unfold loss; dsimp only; positivity)
    have pn : 0 ≤ loss j (p+1) := by unfold loss; dsimp only; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.total_loss (s : State j H lo a b P) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, loss j n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, weight j q := by
    refine path_bound f (weight j) P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => le_weight j p (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact weight_step (high p hp) (high _ h) (s.successor hp h ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss j Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, weight j q := by
      apply prod_pos
      intro q hq
      exact inv_pos.mpr (weight_pos j q (high q (mem_filter.mp hq).1))
    have loss : (∏ q ∈ Q, weight j q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * v) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private def debit (u n : ℕ) : ℚ :=
  if n = 1 <<< n.log2 then (if u < n then W n else 0) else 2 / (u : ℚ)

private lemma credit_sum (s : State j H lo a b P) {T : Finset ℕ}
    (prop : ∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) {u : ℕ} (hu : 0 < u) :
    ∑ n ∈ T, debit u n ≤ (2*((H.length : ℚ)+j) + 4) / (u : ℚ) := by
  classical
  let X := T.filter fun n => n ≠ 1 <<< n.log2
  let F := X.filter fun n => ∃ h ∈ H, h ∣ n
  let G := X.filter fun n => ¬∃ h ∈ H, h ∣ n
  have sub : X ⊆ T := filter_subset _ _
  have first : F.card ≤ H.length := by
    have ok : ∀ n ∈ F, ∃ h ∈ H, h ∣ n := fun _ hn => (mem_filter.mp hn).2
    choose! f mem dv using ok
    refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
    · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
    · intro x hx y hy e
      obtain ⟨p,hp,px,_⟩ := prop x (sub (mem_filter.mp hx).1)
      obtain ⟨q,hq,qy,_⟩ := prop y (sub (mem_filter.mp hy).1)
      subst x y
      exact congrArg (· + 1) (s.unique p hp q hq (f _) (Or.inr (mem _ hx)) (dv _ hx) (e.symm ▸ dv _ hy))
  have second : G.card ≤ j := by
    have div : ∀ n ∈ G, 3 ∣ n := by
      intro n hn
      obtain ⟨mem,no⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n (sub mem)
      by_contra fail
      have pure : Supported 0 [] (p+1) := by
        refine ⟨by rw [Nat.factorization_eq_zero_of_not_dvd fail],?_⟩
        intro c pc d
        rcases supp.2 c pc d with h | rfl | ⟨h,_⟩
        · exact Or.inl h
        · exact (fail d).elim
        · exact (no ⟨c,h,d⟩).elim
      obtain ⟨v,hv,i,eq⟩ := odd_part (by decide : 0 ≤ 3) (fun _ h => by simp at h)
        (by omega) (s.even hp) pure (le_refl (p+1))
      simp [seeds] at hv
      subst v
      rw [mul_one,← pow_succ] at eq
      have bad := (mem_filter.mp mem).2
      exact bad (by rw [eq,Nat.shiftLeft_eq,one_mul,Nat.log2_two_pow])
    let D := P.filter fun p => 3 ∣ p+1
    have card : G.card ≤ D.card := by
      refine card_le_card_of_injOn (fun n => n-1) ?_ ?_
      · intro n hn
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        simpa using (show p ∈ D from mem_filter.mpr ⟨hp,div _ hn⟩)
      · intro n hn m hm e
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        obtain ⟨q,hq,rfl,_⟩ := prop m (sub (mem_filter.mp hm).1)
        simpa using congrArg Nat.succ e
    refine card.trans (le_trans ?_ s.ternary)
    calc D.card = ∑ _p ∈ D, 1 := by simp
         _ ≤ ∑ p ∈ D, (p+1).factorization 3 := by
           exact sum_le_sum fun p hp => (by decide : Nat.Prime 3).factorization_pos_of_dvd
             (by omega) (mem_filter.mp hp).2
         _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have len : X.card ≤ H.length+j := by
    have eq : F.card + G.card = X.card := card_filter_add_card_filter_not _
    omega
  rw [← sum_filter_add_sum_filter_not T (fun n => n ≠ 1 <<< n.log2),add_div]
  apply add_le_add
  · change ∑ n ∈ X, debit u n ≤ _
    calc ∑ n ∈ X, debit u n = ∑ _n ∈ X, 2/(u : ℚ) := by
           exact sum_congr rfl fun n hn => if_neg (mem_filter.mp hn).2
         _ = 2*(X.card : ℚ)/u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr; exact_mod_cast len
  · simp only [not_ne_iff]
    let Y := T.filter fun n => n = 1 <<< n.log2
    calc ∑ n ∈ Y, debit u n = ∑ n ∈ Y, if u < n then W n else 0 := by
           exact sum_congr rfl fun n hn => if_pos (mem_filter.mp hn).2
         _ ≤ _ := by
           rw [← sum_filter]
           apply dyad_sum (v := 1) hu _ (fun n hn => (mem_filter.mp hn).2.le)
           intro n hn
           refine ⟨n.log2,?_⟩
           simpa [Nat.shiftLeft_eq] using (mem_filter.mp (mem_filter.mp hn).1).2

private lemma short_bound (j : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (le : n ≤ u) :
    (loss j n - debit u n) * (M : ℚ) ≤ fee j u n := by
  let k := mult j (n-1)
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  have raw : loss j n * (M : ℚ) ≤ (↑((k+2)*M/(k*n)+1) : ℚ) := by
    refine le_trans (le_of_eq ?_) (roundup (n := (k+2)*M) (mul_pos kp hn))
    simp only [loss,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [sub_mul]
  by_cases e : n = 1 <<< n.log2
  · simpa only [fee,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
    refine le_trans (sub_le_sub raw a) (sub_le_iff_le_add.mpr ?_)
    exact_mod_cast (show (k+2)*M/(k*n)+1 ≤ (k+2)*M/(k*n)+1 - 2*M/u + 2*M/u by omega)

private lemma list_cost (j : ℕ) {u : ℕ} (hu : 0 < u) (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n ∧ n ≤ u) :
    (∑ n ∈ X, (loss j n - debit u n)) * (M : ℚ) ≤ ((l.map fun n => fee j u n).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X (fun n => loss j n - debit u n) h,add_mul]
      refine add_le_add ?_ key
      exact short_bound j hu (pos n h).1 (pos n h).2
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P)
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail j u H + (l.map fun n => fee j u n).sum := by
  obtain ⟨T,prop,hLoss⟩ := s.total_loss
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  let V := fun n => loss j n - debit u n
  have ht := credit_sum s prop hu
  have decomp : (a : ℚ) / b ≤ 1 / (M : ℚ) + (∑ n ∈ T, debit u n) + ∑ n ∈ T.filter (fun n => ¬u < n), V n := by
    refine hLoss.trans ?_
    rw [add_assoc,add_le_add_iff_left]
    have eq : (∑ n ∈ T, loss j n) = (∑ n ∈ T, debit u n) + ∑ n ∈ T, V n := by
      simp [V,sum_sub_distrib]
    rw [eq,add_le_add_iff_left,← sum_filter_add_sum_filter_not T (fun n => u < n)]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro n hn
    obtain ⟨mem,big⟩ := mem_filter.mp hn
    apply sub_nonpos.mpr
    refine le_trans (le_W j n (by omega)) ?_
    unfold debit
    split
    · simp
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast big.le)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), V n) * (M : ℚ) ≤
      ((l.map fun n => fee j u n).sum : ℕ) := by
    apply list_cost j hu
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      exact ⟨by omega,le_of_not_gt (mem_filter.mp hn).2⟩
  have tf : ((2*((H.length : ℚ)+j) + 4) / u) * M + 1 ≤ (tail j u H : ℚ) := by
    have h := roundup (n := (2*(H.length+j)+4)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  have hl := mul_le_mul_of_nonneg_right decomp (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.2.2.1 e.2.1 e.1 X →
    (∀ p ∈ X, p ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 64*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change (decide (j ≤ 2 ∧ 0 < u ∧ u < 2^68 ∧ tail j u H < a*M/b) && l.all (fun n =>
      decide (tail j u H + cost j u l n < a*M/b) ||
      cuts.contains (b*(n-1), a*n-b, n, left j n, nextH H n) ||
      scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨cap,hu,ur,low⟩ := of_decide_eq_true check
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (by have := s.high p (Or.inl hp); omega) (out p hp) (s.even hp) sup (s.lower hp) le ur

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp : p ∈ P := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported j H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have branch := List.all_eq_true.mp branches (p+1) mem
    simp only [Bool.or_eq_true_iff,Nat.add_sub_cancel] at branch
    rcases branch with (done | prev) | recu
    · apply not_le_of_gt (of_decide_eq_true done)
      rw [cost_eq]
      apply s.threshold hu (l.filter (fun n => p+1 ≤ n))
      intro r hr sp le
      exact List.mem_filter.mpr ⟨inside r hr sp le,decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩
    · have key := closed _ (List.contains_iff_mem.mp prev)
      exact key _ (s.remove hp first) (fun r hr => out r (mem_of_mem_erase hr))
    · exact ih (s.remove hp first) (fun r hr => out r (mem_of_mem_erase hr)) recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2 e.2.2.2.1 e.2.2.1 e.2.1 e.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 38 s out pass



-- Each entry records a full residual state. A block recomputes every
-- branch except states already excluded by its explicitly listed children.
private def entry0 : Entry := (638224300637578263106206494792401330903087793286634126062674367,3534884431258526870784764827655478176339665942718470447551,131072,0,[131071,24481,15607,8191,1663,1213,751,127])
private def entry1 : Entry := (15728342465503023270541544450463723,3274339911540803970659746093035,6122,0,[6121,751,607,487,127,13])
private def entry2 : Entry := (2469815249221827,15705296025795,384,0,[383,127,61,47,13,19])
private def entry3 : Entry := (7556761909660950159301322781498529163999037,23768396367323401444320992017438439229,388112,0,[388111,131071,19423,8191,1663,751,61])
private def entry4 : Entry := (19470620285590849420143522810480839667,111408605384307238282929965648883,131072,0,[131071,19423,8191,1663,751,191,127,61])
private def entry5 : Entry := (7648158228638328612501994899,495854939425888133332371,8192,0,[8191,1663,751,607,191,127,61])
private def entry6 : Entry := (1231683322718979,4628346120963,192,0,[191,127,61,47,13,19])
private def entry7 : Entry := (8521521775711547114048683766454255447,89098560124831944100921399410519,24572,0,[24571,8191,4831,1951,751,127,13])
private def entry8 : Entry := (1426723607622025043019,774471830585564235,1952,1,[1951,751,151,127,13])
private def entry9 : Entry := (464912124995635074395613315378207,10091993280969539348622912543,9662,1,[9661,8191,1663,751,127,61])
private def entry10 : Entry := (5875054027486310077107957,1452656084666647645941,4832,1,[4831,1663,751,127,61])
private def entry11 : Entry := (731278117694528469,771388293176277,752,1,[751,151,127,61,13])
private def entry12 : Entry := (548215153478055297,335106427041153,564,0,[563,151,127,61,13])
private def entry13 : Entry := (2290913227251083948643,292806990367339107,4832,1,[4831,487,127,47,13])
private def entry14 : Entry := (474210976454374653,158737162007805,488,1,[487,151,127,47,13])
private def entry15 : Entry := (306418699730864286620245218770388263308290100371,5834810883798377646460926822097965912099987,19424,0,[19423,12241,8191,6007,103,61])
private def entry16 : Entry := (1397982678119554864715001,1300563934851160151289,1532,0,[1531,751,607,103,61])
private def entry17 : Entry := (975499233985953261,2444637543726573,488,0,[487,383,103,47,19])
private def entry18 : Entry := (2003078509211403,9114172239627,384,0,[383,103,61,47,19])
private def entry19 : Entry := (3815163744067998621,1374622219981725,4832,1,[4831,103,61,47])
private def entry20 : Entry := (50776407747,847412931,62,1,[61,47,13,19])
private def entry21 : Entry := (627059989439768781,1341116211980493,384,0,[383,191,127,103,37,31])
private def entry22 : Entry := (4401671347430996624990199,3608519785546661683191,1664,0,[1663,1531,743,127,73])
private def entry23 : Entry := (2326812343267581,7942320287997,384,1,[383,127,73,31,13])
private def entry24 : Entry := (28277347443929563079997,11026800295419913533,6144,0,[6143,3967,191,127,73,13])
private def entry25 : Entry := (3830376608666110737,1922200726817553,3302,1,[3301,191,73,31])
private def entry26 : Entry := (18605574593436737633389134003207,222245473521287062827613191,63488,1,[63487,18541,8191,1663,191])
private def entry27 : Entry := (23024882072816817935386068678129812957139199619557418093619081,1383491133635409213530361322931276128701688272518752137,8126432,1,[8126431,4194271,524287,149503,16381,1663,191,127])
private def entry28 : Entry := (675524453348754099552224747061060434481795838281,284775687444785742603413300169531309961545,524288,1,[524287,253951,149503,131071,16381,1663,191,127])
private def entry29 : Entry := (33936898583126546974839712409271,439665938822763940788463287,131072,1,[131071,16381,1663,191,127,73,31])
private def entry30 : Entry := (15806114636484210844221,1290190581249073725,8192,1,[8191,1663,191,127,73,31])
private def entry31 : Entry := (1160368557608637,933546118845,192,1,[191,127,73,31,13])
private def entry32 : Entry := (439546021848604104608409685045538465487861,6660269843814812212117803925048368117,13184,0,[13183,12241,8191,6143,73,31])
private def entry33 : Entry := (2723787382638382460851667982399387,470342356823698455783137392539,8192,0,[8191,6143,6121,103,73,31])
private def entry34 : Entry := (1758955648205512489369781358648603,146726357005788655772396248347,8192,1,[8191,6121,3967,103,73])
private def entry35 : Entry := (35082907912374777425244573,12938177347777978249629,3968,1,[3967,3061,103,73])
private def entry36 : Entry := (8843687399136571067619,5489381236621610211,3062,1,[3061,103,73,31])
private def entry37 : Entry := (3635934138882504621874038754298627910806301,5639319686411274967157775744989932317,1048448,1,[1048447,524287,131071,3967,823,383,73])
private def entry38 : Entry := (6614552033884793730411235761309,29184258349864863667444893,131072,1,[131071,8191,3967,823,383,73])
private def entry39 : Entry := (1887099774461109,3017880790197,384,1,[383,103,73,31])
private def entry40 : Entry := (17962180939407340164321,1289697098145027297,8192,1,[8191,887,487,127,13])
private def entry41 : Entry := (2472284927266713,3262847618969,488,2,[487,127,37,13])
private def entry42 : Entry := (17612250725132440055930867977727568905741046333,141844006262024300815098826444772832743997,131072,1,[131071,98047,75181,15607,8191,13])
private def entry43 : Entry := (906186855222954437087114648719292907,14639403074257724137218258860523,61562,1,[61561,8191,1951,383,127])
private def entry44 : Entry := (31071522146024749491297,4034591760195740769,8192,1,[8191,1951,383,127,37,13])
private def entry45 : Entry := (17932561854585304531236271617329091119383497,21293634705977990365102439532635849673,524288,1,[524287,262111,131071,37591,1663,383,61])
private def entry46 : Entry := (130493235974733171274305369124521,901698607599091852370882217,131072,1,[131071,37591,8191,1663,383,61])
private def entry47 : Entry := (827148334003575477250724991,7545358835998196667519,31232,1,[31231,8191,1663,383,127,37])
private def entry48 : Entry := (26484849476596185752961,1089594272303867265,8192,1,[8191,1663,383,127,61,37])
private def entry49 : Entry := (2976757966439762427,331611538508283,1532,1,[1531,127,61,37,13])
private def entry50 : Entry := (1944322643004417,1485596724225,384,1,[383,127,61,37,13])
private def entry51 : Entry := (5076560425599,17088950911,128,2,[127,61,37,13])
private def entry52 : Entry := (287884892111556835560626708087178639963,1087065787352919024139370936777307,524288,1,[524287,131071,24571,8191,823,61,37])
private def entry53 : Entry := (549097902697485986798502934627749,3120734577275095006824252837,131072,1,[131071,24571,8191,823,61,37])
private def entry54 : Entry := (3388464178878753,1148026575137,824,2,[823,61,37])
private def entry55 : Entry := (8858752591987467,21977639551755,752,0,[751,383,37,31,13])
private def entry56 : Entry := (655293717,17759509,38,2,[37,31,13])
private def entry57 : Entry := (571311,47023,4,2,[13,19])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block0 : excluded entry0 := by
  apply exclude entry0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block1 : excluded entry1 := by
  apply exclude entry1 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block2 : excluded entry2 := by
  apply exclude entry2 [entry0,entry1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block0,block1,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block3 : excluded entry3 := by
  apply exclude entry3 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block4 : excluded entry4 := by
  apply exclude entry4 [entry3]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block3,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block5 : excluded entry5 := by
  apply exclude entry5 [entry4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block4,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block6 : excluded entry6 := by
  apply exclude entry6 [entry5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block5,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block7 : excluded entry7 := by
  apply exclude entry7 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block8 : excluded entry8 := by
  apply exclude entry8 [entry7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block7,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block9 : excluded entry9 := by
  apply exclude entry9 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block10 : excluded entry10 := by
  apply exclude entry10 [entry9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block9,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block11 : excluded entry11 := by
  apply exclude entry11 [entry8,entry10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block8,block10,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block12 : excluded entry12 := by
  apply exclude entry12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block13 : excluded entry13 := by
  apply exclude entry13 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block14 : excluded entry14 := by
  apply exclude entry14 [entry13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block13,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block15 : excluded entry15 := by
  apply exclude entry15 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block16 : excluded entry16 := by
  apply exclude entry16 [entry15]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block15,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block17 : excluded entry17 := by
  apply exclude entry17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block18 : excluded entry18 := by
  apply exclude entry18 [entry16,entry17]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block16,block17,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block19 : excluded entry19 := by
  apply exclude entry19 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block20 : excluded entry20 := by
  apply exclude entry20 [entry2,entry6,entry11,entry12,entry14,entry18,entry19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block2,block6,block11,block12,block14,block18,block19,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block21 : excluded entry21 := by
  apply exclude entry21 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block22 : excluded entry22 := by
  apply exclude entry22 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block23 : excluded entry23 := by
  apply exclude entry23 [entry22]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block22,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block24 : excluded entry24 := by
  apply exclude entry24 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block25 : excluded entry25 := by
  apply exclude entry25 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block26 : excluded entry26 := by
  apply exclude entry26 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block27 : excluded entry27 := by
  apply exclude entry27 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block28 : excluded entry28 := by
  apply exclude entry28 [entry27]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block27,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block29 : excluded entry29 := by
  apply exclude entry29 [entry28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block28,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block30 : excluded entry30 := by
  apply exclude entry30 [entry26,entry29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block26,block29,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block31 : excluded entry31 := by
  apply exclude entry31 [entry24,entry25,entry30]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block24,block25,block30,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block32 : excluded entry32 := by
  apply exclude entry32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block33 : excluded entry33 := by
  apply exclude entry33 [entry32]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block32,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block34 : excluded entry34 := by
  apply exclude entry34 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block35 : excluded entry35 := by
  apply exclude entry35 [entry34]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block34,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block36 : excluded entry36 := by
  apply exclude entry36 [entry33,entry35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block33,block35,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block37 : excluded entry37 := by
  apply exclude entry37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block38 : excluded entry38 := by
  apply exclude entry38 [entry37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block37,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block39 : excluded entry39 := by
  apply exclude entry39 [entry36,entry38]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block36,block38,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block40 : excluded entry40 := by
  apply exclude entry40 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block41 : excluded entry41 := by
  apply exclude entry41 [entry40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block40,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block42 : excluded entry42 := by
  apply exclude entry42 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block43 : excluded entry43 := by
  apply exclude entry43 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block44 : excluded entry44 := by
  apply exclude entry44 [entry42,entry43]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block42,block43,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block45 : excluded entry45 := by
  apply exclude entry45 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block46 : excluded entry46 := by
  apply exclude entry46 [entry45]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block45,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block47 : excluded entry47 := by
  apply exclude entry47 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block48 : excluded entry48 := by
  apply exclude entry48 [entry46,entry47]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block46,block47,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block49 : excluded entry49 := by
  apply exclude entry49 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block50 : excluded entry50 := by
  apply exclude entry50 [entry44,entry48,entry49]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block44,block48,block49,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block51 : excluded entry51 := by
  apply exclude entry51 [entry41,entry50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block41,block50,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block52 : excluded entry52 := by
  apply exclude entry52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block53 : excluded entry53 := by
  apply exclude entry53 [entry52]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block52,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block54 : excluded entry54 := by
  apply exclude entry54 [entry53]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block53,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block55 : excluded entry55 := by
  apply exclude entry55 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block56 : excluded entry56 := by
  apply exclude entry56 [entry21,entry23,entry31,entry39,entry51,entry54,entry55]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block21,block23,block31,block39,block51,block54,block55,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block57 : excluded entry57 := by
  apply exclude entry57 [entry20,entry56]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block20,block56,by simp⟩

private lemma start {X : Finset ℕ}
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 3 < p ∧ p ∉ ({5,7,11,13,17,19,23,43,137,257,547} : Finset ℕ))
    (div : (∏ q ∈ X, ordCompl[2](q+1)) ∣ 2223*(∏ q ∈ X,q))
    (lo : (571311/524288:ℚ)*(1-1/2^90) ≤ ∏ p ∈ X,A p)
    (hi : (∏ p ∈ X,A p) < (571311/524288:ℚ)) :
    State 2 [13,19] 4 47023 571311 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 2 else if c ∈ X ∨ c ∈ [13,19] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, ordCompl[2](p+1) ≠ 0 := fun p _ => (Nat.ordCompl_pos 2 (by omega)).ne'
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr np)
      (mul_ne_zero (by decide : (2223:ℕ) ≠ 0) (prod_ne_zero_iff.mpr pp))).mpr div c
    rw [Nat.factorization_prod np,Nat.factorization_mul (by decide) (prod_ne_zero_iff.mpr pp),
      Nat.factorization_prod pp] at h
    have ep : (∑ p ∈ X, p.factorization c) = if c ∈ X then 1 else 0 := by
      calc
        _ = ∑ p ∈ X, if p = c then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(prime p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have eq (p : ℕ) : (ordCompl[2](p+1)).factorization c = (p+1).factorization c := by
      rw [Nat.factorization_ordCompl]
      simp [Finsupp.erase,show c ≠ 2 by omega]
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,eq,ep] at h
    have value : Nat.factorization 2223 c = if c = 3 then 2 else if c ∈ [13,19] then 1 else 0 := by
      rw [show (2223:ℕ) = 3*3*13*19 by decide,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        (by decide : Nat.Prime 3).factorization,
        (by decide : Nat.Prime 13).factorization,(by decide : Nat.Prime 19).factorization]
      simp [Finsupp.single_apply]
      split_ifs <;> omega
    rw [value] at h
    by_cases mem : c ∈ X
    · have out := (prime c mem).2.2
      have miss : c ∉ [13,19] := by simp at out ⊢; tauto
      simpa [mem,miss,show c ≠ 3 by have := (prime c mem).2.1; omega] using h
    · simpa [mem] using h
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 2 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [13,19] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · decide
  · intro p hp
    obtain ⟨pp,gt,_⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := supply c (by omega)
      by_contra h
      rw [if_neg h] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt,_⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
        rcases h with rfl|rfl <;> norm_num
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · intro p hp
    rcases hp with mem | mem
    · obtain ⟨pr,gt,out⟩ := prime p mem
      simp at out
      by_contra! le
      interval_cases p <;> norm_num at pr <;> omega
    · simp at mem
      omega
  · decide
  · norm_num at hi ⊢
    linarith
  · norm_num [M] at lo ⊢
    linarith

end Capacity2223

open Capacity2223

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro R _ prime div lo hi
  exact block57 R (start prime div lo hi) (fun p hp => (prime p hp).2.2)
