import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1

/-!
# The 257 case with 5 but no 13 in the first residual shift

We follow @Wrosoly's #109667 and use @adammcarter's path bound. Removing
the nine fixed primes gives a target ratio of 150345/131072. Every shift
of a remaining prime may draw factors from its predecessors, 5 and 13, or
the two remaining copies of 3. The least remaining prime is special only
at the first step of the scan.

A root p accounts for its entire path. If every possible successor q has
q+1 ≥ k*p, this path costs at most (k+2)/(k*(p+1)) in reciprocal deficit.
For each non-dyadic shift allow 2/u against a divisor it consumes. Shifts
above u use at most that allowance or come from a geometric series of total
cost at most 4/u. We sort the small shifts and discard the high end until
the accumulated cost could cover the deficit. The certificate checks the
surviving branches, with u chosen so six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FiveGap257

private def M : ℕ := 10^42
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  forceNat (Nat.gcd p m) fun d => d == 1 || d == p

private def test (p : ℕ) : Bool :=
  screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  test p &&
  cond (Nat.ble 548 p) true (!([5,7,11,13,23,43,137,257,547].contains p)) &&
  screen 21182092434417033666618815554581991370210897879442886833931800013341764456808430966790725601695015198653794382959484745671511269538381221657391022540049301587912613472300617827894437364863456520035087716744611828560638118198694446201990778034843732159205063128514895179420781375006790328983225153560573448632300813814702389141360041627911823262073914923996312354139960350727582917171100807621424448216487495359961780298300111777798318893986947350306616325563234923604586121556306237307068823435285305245801905257492630778409426539621203656819509775775098580908912768598013255283720758504584693364032670146375938376753965952203790175109907835915278768975951909878691712670311415387713449297652800878467069417366894208538303412404268017402439556581087340541922880907864572117188092655754227598134853705945771518232367771634230583051702825344653328896871503887318318699579325517375763000884748235502604959868859950713668938895488099954067325693257687045373015308581590841968649312450562880463601473151670274827432191926602509811745534613270566104105768320820992090888125484632179081632154753880513565796512341608216804032587192664934135896037398457119385758991736906272897794593474849149205567413067238620721731428624969698501859937657197825820776616890849935830431135968077118725392472950910883336166432369492335696946170027741739058339274842572318255409067739956686229570092010231754868757920536188199545162363826951282246222636809180565012087921526592905976668609032240143120348942034601487449050923404853354518466769983977522653281364220410087405747782396629459781210519413535932346826533369216152608342651862557316595958204081386185431664765990036214339283818531561740755255152531922731177808832760313378690401983232274678863841142800395345626911800118659015820703006829639865718871093044058655710235644520896625947022655150713942032230258379141013832933995319523548207459591799679450453265218268628684242741848057581175265897400640663588958224797607276938619105392957121347565420534917542651246805280130384880780569088041908218633281564968338701204187496284830531845936517442185539395775796470644652922461665610578241691507065795929105204756141614386730474093055855648585099725662666027086051156572483737070578062010384827460050012456346106449915021438015957768920718074155947874784679605615925196364695659414248061262018815809645058369049834501768853452379016105022590430669793039218997918515892584709020626035837320542020280051618180873260596395098962699838587067475025067730893112373666326743222125384578285833373104841380049228612149083670827426029357124736932972655963045152054088944823301695847740598935354024139872765124007029735525404624058207985935356319353352820175078901490869674664120656483347585165894689658425263837192723996691539226914209464557528592045497633214134977597619639281735619293917212577804060545533290258949206055588531517246833411359751673273945641231646549940800613335628737675309314992478642086125411495540869303145766549202138656886856745252440335567145275771666237840702643264552652675358655789179775048250830510533141550426251536117868055680738353132342883549620119207073248948480443476565362204822019752204540328588160413832470012011183636192665910678287051321959016572680419484650229372225686742124820744145754108438763033191535177454996972614345580697897131415636331700550415606560076195568248855491501008651535612899648382610573740587436864982178697473258559621775079565697422545313863760709527228487815538564291179440593264912856915066697220054638330807372903691801649138286532040133900321321907303715144549107050499724467049471249517807852830196183117692162920688746409452545279051558549146514142970737660239164915950348793303362535602886011916670920112475859942595754996025542174221560586092749034899567818008564155050050230372303514883876960619357234030888487040420355257684980247184631444216820142693599238515920283579229966557497652720211613442627698779385318758296868451906113444001772918723004898776210938110686754703474082123715612952398060750861940509054784214503675923094327591277035332987358357283678831480865140925561814202131712847474366626792070900882638787091995522818051474994840184535817172604137354470544386013865151315143736149939894583023427708281040508761260358930995712947582989789959624222612465394009666868038993690497885293110235809780701649903058320665966729565269584538529939782590153721197272561807565248257842763794625942800264920656099899692341046582017932189812587312634008448115708470893206897779354028322911831536216248266157489839585080776259932707352060584655748829565058046947824095557474440948314686324352454740413941746607568164733309067666849793720291012706577763834624470481380880162062961568695811556097698580965322113540785834133302552064569358196778041563534115907737220938769208672097588226097856857539631296588779793576109130497062515331428202625440574406646865008696778993157876349234471749264497615194722586606375202348320613599601861906305074720000533537281114200096948471125468354355374114359884278121057491903956452721414355283180395309400295121152937078738245212259357330237502626811084024860641581647455021982619707240840927124223026181650200128253079612757530032593402552790367370243123143137299822181540343902685279144346875902759852861431739672641812606443201669263783778349951640952756714861983718886122476736585358961320242355562269714280107422535305859091985639354536476518259001360105782111060887274396962030210283261201656391182127928319336532658413257986532508933614604694544503314523679022434458407565487305558903035323644220535532741998080442351886506902535455707508269102352606715003324480195070612140701553162037464642755285802578852652262373600065174415204140424561695029739786090526393328519889335407731143816838799301446546665920176459192401241987118521658110763876141835535536158259002522091349417857337642322736158329353530965776781468099369826985796295629386565974982446333771679308724854606533786772594919596067184082459702184474040885894665767988308515507854532565969339674726712700604946949516128404867092225721101975165452334590189601925877449129243782142706885951781545841934586433224853219912577344356118494312476494887723334644034602784572372567977933492899360408798224569798477708251686964802117869961817774028329791548593475687137612347165718327208525879656780095096310209395090563598960100161120990261649098367935177299070728531881409610979678199020903825728323266394775562163737959472499900861076891452002175196382018234104060023619463025373435843041435296818735307529887233897943943104683303670384720752538085046740368438561288035969017764460198533369981924452983447649562656114102651543129123610100187422468880105752878087736870847994924485213636901324304014450381644464583762069478933844778053511466873278823584661825933053405575102401384006121500719679632104668964732894412458550162218822200097458398752744328061140503637696177010315791267285624614875488392863904861130043181276570723316530362887773875572850229510880579433103256621697037513977873415380329418638823896478295334206465632874362285109087398302061543903411603984208440756461538705262701594173626475570224181300129282789216618102514440295442407875126567046788468948668397854632490927944099392970224440343862394103559809054327339349084587243860708338354651774323992738750873130387442401418073570230611052338150218803377429884590999345361589610326527792186899846821851056802136200424347120778152783175914068166798225302600636009186612919685687465476765875922649220501145518215313169856594564412211408988301095144198031300981923756192544905941457684897791656688505744814293712110839976612262218931574885219956200579650664472517033099430732120141807574751139193999028623810809585874131208659905989389716444314028665289430146711372063249608719880762410409829851124145612719652831754990517838107051347853159753425679978944673915877764527585900978386838983190999671834733070678928691477284915290425058437691637923180520894184264136496545137185671640139319280430493884125325092107228873341640736919444780053246515582794114528266927907442730958478192182396767766843998653081292700138121795615587008255940005536900384151847607166013506656763718742523537648030793568135454068432916296346145093182509492017243068265762645914740269251248600906922719312029306511937401690931501152817514205280356416932594414538423042608749776074092224069690150345915688757844460305679421626666434533987310869916150312780996862732835349036045712102806340132522945885402326288898555053706589796867915750937520976196948889053152266026806406920952919005291221310479472209217785888869782766020470477387574360024377374956661623413582186893837186433102941471054884131211358447829794082810059592006266006336558748604909217037715620762733947889040510548919358840464574163114713956312101468435772341038204105649724883019871069078012912545482270823113968231110976165507664888281972128553368595562433131645335132030213601631624293654047557213505150613698398485223098919562229914413620772514463644217975118703308757478511509576434246404928780451182831947847442179867795642817224620446188604023174063796911760818446455982252893973358797527839184041222432824839385684733007204002367786903499902736532723131476226906766742923471566308759974855733339965601267199228390433735584098576285631242801980669837393077510653131037053874216544559032281910808393227100435416232309013196897054213842729118176970948656788530873916699367552325014432018900753759708090581777465073748627306525062861907069281460103253540249808095346948000524339580610905402674528884294280807652264882836187241021028923588214842712733992796092066639708116763903395533400692746788735590126475036673912384453817420449770489359117179633989402649111130607784024042953596360402833814175181228473995270748564316401678823614329404777733073403843112595369911320061685568648160925489182796423460369519490683271404830552375479058942527908170636972605653308261965252317084471544512213824747936329694956936698903004845443036292266502471561081080095155767142959073927680722452829618028831521477295054365292976532244256617967687911574993353069621087873102775455241586283063770395519155749257925497206545676121352517258209578999285529441423890478609018827004439228327112018613969223114845610245926101598247870612561996457111048515918888835714227506226294724159156792779916786928512795701642126848956437078525247059774766489065779957634031850244810718697918884017369877350671075175236133647262654067668174328308457655686597537308536353355896143009924903846957440277450683126739146403286129183548010279568606526835945824967505084418376873648719611252913144702050971189210409150752655532902580388609314760581633427854516014318900008300688333468577071737283498168586677579814248234446768524751650867816388217659532170289650540212844746474769919129807799370799967267519210792368889001632114508805927030064173931538899379324712315186706954497441000803185063672485500922020024494247153606096893375123551893312000914852744249876299127143338059452667706058867484894573553220388091707135882914451734988536092694518062023036276589171504818948876308563353587742600744865921089113926650737121418273258366351984398877721606817441810227743291631418774502657562321062407334073376864284280710823254931087614764052640297028837014540604912586412148752798688119272113084255629528801462795787293365099386619555956218054348908429462064859224111325758795569640030656920965191082371005754850297024790262614573841649358049222310825539934816179642162891331088397572141439414490183116566632061215449334281957685958554228789867713867108839113782266475116317894302277467280419578134848077806006265282969974635129204566669905034648996685480051822194637454353649312268051513456074933556845287886075974271981796108318444218974662185502198458601043845784796082389546601137839406459666098482047901279201947992312883813633159823943830227747873542931510059744309211014441334829872908924350555960357775084528464673096657889719015294274851004686368278079588678550256831190931636614886955745165967417629314928528924030804657518051702724812588160654543045954701144677242827820742747935480633858563373564776896644762234811552332993481667676188329566966291597964487027787260958892204108996027582343609614956268217640523227089131623295694461172723617885003438768028343109971320783026169793699567844954108328068232178466483566966364395301424703603512453095017461449702181884444839363393967243355821571219497636552454931339783607204941996917177261083048887715976053859683038224203736566007824703127234235902115738317677034784936677573631378430380618255847159881257613182322536266998754050054953965232721528255752711773690121961453346634507394596577861998189885362929500886765245991286512814192975164939839207760736489384292705075656550437439866878308005494552946215266596988502474577446331678381558341674681081623165205770149041728326586252039852010302978448753922055907951003899249868465594523626880824437933231865874443976634985493467529508577784719319740540793634070664455076810257901110785909295759786308283393215558017815233307430673007753064991060026051674684082655444959445831261254622856430370734097264500749959569630154832581120294477920991618813290426678111840885246431243122479280924503373802650039270751771418295750294734116652673528323754220754453730537263416057938200239429323283672981196729707453251435491007493846128356025803132231165258516940472495402365727162262548181770729156829382436603981208239896559504538146902485130586513384646786077223294167795910008969487441619941625241358046165120649991836314578766078850485736771609078895491476164598712923552357787325183620820862681930735768954607520905995 p &&
  screen 60397970795664538656023820901073662355736130277374951931712755048637285771836883639954637306728698954333722900861890075586849762471947481380337882526161938449938794834287093077293767164594213364240434504508254018549240103693898183802096267409855983468410894085440531687152853713237978461243293464169136711922458065571872270924484767966565656325560449234574021692297920844499713460570302991652588060417111124940554505981820670718957156798641507312747026640732432800615488466909017079606615133010200662903116720269204934092574542524843130253426811653097863104781465732187514485260993675340772493296598658652481839195102175518118756896363012585675757539396939673212947741052306905802044698534650417325619114155744384204899929354181143782842106485763473141110482385989173566510244631857845337076945215879840267715815616218379942152384033802329353304838471705693462555077859545668358558559297631210123662973121186989997657163366625721304591048755898390142619793864791242753821291649186820941128254004429679615320604552435640920445040519983395886735845346048333420933440567363448578066929184701983033701870179424336503544756173934102537900491951578861923557542885700221863244706558698957112419793846965030702278120668976204155624356391890663821258077022658532182573002605099892121428427676222855164682744375253332926881270785002800805197989626835 p &&
  screen 2210661379279769093665509459861509141624584801372897217376275364202742482760668307598956963 p &&
  screen 60983856340839443911 p

private def mult (j p : ℕ) : ℕ :=
  cond (keep (2*p-1)) 2 <| cond (keep (4*p-1)) 4 <| cond (j == 0)
    (cond (keep (8*p-1)) 8 10) 6

private def fee (j u n : ℕ) : ℕ :=
  forceNat (mult j (n-1)) fun k =>
  (k+2)*M/(k*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def layer (u n : ℕ) (r l : List ℕ) :=
  cond (Nat.ble n u) (cond (keep (n-1)) (n :: r) r) l

-- Once n is the first shift above lo, the cutoff is below 64*n.
-- When the base is coprime to three, only one exponent parity survives.
private def emit (lo u v : ℕ) (l : List ℕ) : List ℕ :=
  forceNat (v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v) + 1) 0)) fun n =>
  forceNat (n%3) fun r => cond (r == 0)
    (layer u n (layer u (2*n) (layer u (4*n) (layer u (8*n) (layer u (16*n) (layer u (32*n) l l) l) l) l) l) l)
    (cond (r == 1)
      (layer u (2*n) (layer u (8*n) (layer u (32*n) l l) l) l)
      (layer u n (layer u (4*n) (layer u (16*n) l l) l) l))

private def walk (j lo u : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], v, l => emit lo u v (cond (j == 0) l
      (emit lo u (3*v) (cond (j == 1) l (emit lo u (9*v) l))))
  | h :: H, v, l =>
    walk j lo u H v (cond (Nat.ble (h*v) u) (walk j lo u H (h*v) l) l)

private def roots (j lo u : ℕ) (H : List ℕ) := walk j lo u H 2 []

private def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.ble y x) (x :: y :: ys) (y :: place x ys)

private def decreasing : List ℕ → List ℕ
  | [] => []
  | x :: xs => place x (decreasing xs)

private def discard (j u : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | g, n :: ns => forceNat (fee j u n) fun d =>
    cond (Nat.ble g d) (n :: ns) (discard j u (g-d) ns)

private def tail (j u : ℕ) (H : List ℕ) : ℕ := 2 + (2*(H.length+j) + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private def skip (initial : Bool) (n : ℕ) := initial && (n % 5 != 0 || n % 13 == 0)

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × Bool × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b, m =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (skip m n || cuts.contains (n, a*n-b, b*(n-1), left j n, false, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)) false)

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma mem_place (x y : ℕ) (l : List ℕ) : y ∈ place x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [place]
  | cons n l ih =>
    rw [place]
    cases Nat.ble n x <;> simp [ih]
    tauto

private lemma mem_decreasing (y : ℕ) (l : List ℕ) : y ∈ decreasing l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [decreasing,mem_place,ih]

private lemma place_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (place x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [place]
  | cons y l ih =>
    rw [place]
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp h
    by_cases le : y ≤ x
    · rw [Nat.ble_eq.mpr le,cond_true]
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact le
      · exact le_trans (ge z mem) le
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      refine List.pairwise_cons.mpr ⟨?_,ih sorted⟩
      intro z hz
      rcases (mem_place _ _ _).mp hz with rfl|mem
      · exact le_of_not_ge le
      · exact ge z mem

private lemma sorted_decreasing (l : List ℕ) : (decreasing l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [decreasing]
  | cons x l ih => exact place_sorted x ih

private lemma discard_mem {n j u g : ℕ} {l : List ℕ} (order : l.Pairwise (· ≥ ·)) (mem : n ∈ l)
    (ge : g ≤ ((l.filter (fun x => n ≤ x)).map (fee j u)).sum) : n ∈ discard j u g l := by
  induction l generalizing g with
  | nil => simp at mem
  | cons x l ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp order
    have nx : n ≤ x := (List.mem_cons.mp mem).elim (fun e => e.le) (bound n)
    rw [discard,forceNat_eq]
    by_cases done : g ≤ fee j u x
    · rw [Nat.ble_eq.mpr done,cond_true]
      exact mem
    rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp done),cond_false]
    simp [nx] at ge
    apply ih sorted _ (by omega)
    by_contra no
    have e := (List.mem_cons.mp mem).resolve_right no
    have empty : (l.filter fun y => n ≤ y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨my,le⟩ := List.mem_filter.mp hy
      have yn := bound y my
      have : n = y := le_antisymm (of_decide_eq_true le) (e.symm ▸ yn)
      exact no (this.symm ▸ my)
    simp [empty] at ge
    exact done ge

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen,forceNat_eq] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([5,7,11,13,23,43,137,257,547] : List ℕ).contains p = false := by simpa using out
  simp only [keep,test,forceNat_eq,screen_ok _ hp,no]
  simp

private lemma mem_layer {u n x : ℕ} {r l : List ℕ} :
    x ∈ layer u n r l ↔ (n ≤ u ∧ ((x = n ∧ keep (x-1) = true) ∨ x ∈ r)) ∨
      (¬n ≤ u ∧ x ∈ l) := by
  by_cases le : n ≤ u
  · simp only [layer,Nat.ble_eq.mpr le,cond_true,le,not_true_eq_false,false_and,or_false,true_and]
    by_cases eq : x = n
    · subst n; cases keep (x-1) <;> simp
    · cases keep (n-1) <;> simp [eq]
  · simp [layer,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),le]

private lemma layer_old {x : ℕ} {r l : List ℕ} {u n : ℕ} (h : x ∈ l) (a : x ∈ r) :
    x ∈ layer u n r l := by
  rw [mem_layer]
  by_cases le : n ≤ u
  · exact Or.inl ⟨le,Or.inr a⟩
  · exact Or.inr ⟨le,h⟩

private lemma emit_old {x : ℕ} {l : List ℕ} (h : x ∈ l) (lo u v : ℕ) : x ∈ emit lo u v l := by
  simp only [emit,forceNat_eq,cond_eq_ite]
  split_ifs <;> (repeat' apply layer_old h) <;> exact h

set_option maxHeartbeats 1500000 in
private lemma emit_new {x i v lo u : ℕ} (l : List ℕ)
    (e : x = 2^i * v) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) : x ∈ emit lo u v l := by
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
  let r := cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0
  have rv : r ≤ i := by
    unfold r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true]
      exact (Nat.log2_lt (Nat.div_pos le pos).ne').mpr ((Nat.div_lt_iff_lt_mul pos).mpr (lt.trans_eq e))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      omega
  let n := v <<< r
  have high : lo < n := by
    unfold n r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true,Nat.shiftLeft_eq,mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp ((Nat.log2_lt (Nat.div_pos le pos).ne').mp (by omega))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false,Nat.shiftLeft_zero]
      omega
  have rep : x = 2^(i-r) * n := by
    rw [show n = v <<< r from rfl,Nat.shiftLeft_eq,mul_comm v,← mul_assoc,← pow_add,Nat.sub_add_cancel rv,e]
  have cap : i-r ≤ 5 := by
    by_contra! bad
    have : 2^6*n ≤ x := by rw [rep]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    omega
  rw [emit,forceNat_eq,forceNat_eq]
  generalize hn : v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0) = y
  change n = y at hn
  subst y
  simp only [cond_eq_ite,beq_iff_eq]
  split_ifs <;> simp only [mem_layer,allowed,and_true] <;>
    interval_cases i-r <;> norm_num at rep <;> omega

private lemma walk_old {x : ℕ} {l : List ℕ} (mem : x ∈ l) (j lo u : ℕ) (H : List ℕ) (v : ℕ) :
    x ∈ walk j lo u H v l := by
  induction H generalizing v l with
  | nil =>
    rw [walk]
    apply emit_old
    cases (j == 0) <;> simp only [cond_true,cond_false]
    · apply emit_old
      cases (j == 1) <;> simp only [cond_true,cond_false]
      · exact emit_old mem _ _ _
      · exact mem
    · exact mem
  | cons h H ih =>
    rw [walk]
    apply ih
    cases Nat.ble (h*v) u <;> simp only [cond_false,cond_true]
    · exact mem
    · exact ih mem _

private lemma walk_new {j lo u x : ℕ} {H : List ℕ} (cap : j ≤ 2)
    (good : ∀ h ∈ H, Nat.Prime h) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) (l : List ℕ) {b v i : ℕ}
    (rep : x = 2^i * (b*v)) (dv : v ∣ 3^j * H.prod) : x ∈ walk j lo u H b l := by
  induction H generalizing v b l with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨k,le',rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    rw [walk]
    by_cases zero : k = 0
    · apply emit_new _ (i := i) _ lt le small allowed res
      simpa [zero] using rep
    · rw [show (j == 0) = false by simp; omega,cond_false]
      apply emit_old
      by_cases one : k = 1
      · apply emit_new _ (i := i) _ lt le small allowed res
        simpa [one,mul_comm b] using rep
      · have two : k = 2 := by omega
        rw [show (j == 1) = false by simp; omega,cond_false]
        apply emit_old
        apply emit_new _ (i := i) _ lt le small allowed res
        rw [two,show (3:ℕ)^2 = 9 by decide,mul_comm b] at rep
        exact rep
  | cons h H ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ H, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * H.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    rw [walk]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have e : x = 2^i * (h*b*w) := by rw [rep]; ring
      have hi : h*b ≤ u := le_trans (Nat.le_of_dvd (by omega : 0 < x)
        (show h*b ∣ x by rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) le
      rw [Nat.ble_eq.mpr hi,cond_true]
      exact walk_old (ih tg l e (Nat.dvd_of_mul_dvd_mul_left ph.pos dv')) _ _ _ _ _
    · exact ih tg _ rep ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv')

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {j n : ℕ} {H : List ℕ}
    (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) :
    ∃ v, v ∣ 3^j * H.prod ∧ ∃ i : ℕ, n = 2^i * (2*v) := by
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
  refine ⟨v,seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 2) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ))
    (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (small : u < 64 * (lo+1)) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part (by omega) even supp
  have res : (p+1)%3 ≠ 1 := by
    intro h
    have d : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  exact walk_new cap good lt le small (by simpa using keep_ok hp out) res [] e hv

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 2
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  high : ∀ h, h ∈ P ∨ h ∈ H → 3 < h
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
    split_ifs with nine three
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
    (out : p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ))
    (d : c ∣ p+1) : mult j c * c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  rw [eq,mul_right_comm]
  apply Nat.mul_le_mul_right
  have live : keep (2*v*c-1) = true := by
    rw [mul_right_comm,← eq,Nat.add_sub_cancel]
    exact keep_ok (s.simple p hp).1 out
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  have rule : j = 0 → v < 5 → v = 1 ∨ v = 2 ∨ v = 4 := by
    intro z small
    have miss (t : ℕ) (pr : t.Prime) (lt : 2 < t) (le : t ≤ 3) : ¬t ∣ v := by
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
    omega
  by_cases h : v = 1 ∨ v = 2 ∨ v = 4
  · rcases h with rfl|rfl|rfl <;> norm_num at live <;>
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

private lemma State.total_loss (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ)) :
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
      exact weight_step (high p hp) (high _ h) (s.successor hp h (out p hp) ((hf p).1 h))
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
      obtain ⟨v,hv,i,eq⟩ := odd_part (by omega) (s.even hp) pure
      simp at hv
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
  · simpa only [fee,forceNat_eq,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,forceNat_eq,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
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
    (out : ∀ p ∈ P, p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ))
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail j u H + (l.map fun n => fee j u n).sum := by
  obtain ⟨T,prop,hLoss⟩ := s.total_loss out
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

private def First (m : Bool) (X : Finset ℕ) :=
  ∀ p ∈ X, (∀ r ∈ X, p ≤ r) → skip m (p+1) = false

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2.2 e.1 e.2.1 e.2.2.1 X → First e.2.2.2.2.1 X →
    (∀ p ∈ X, p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P) {m : Bool} (mk : First m P)
    (out : ∀ p ∈ P, p ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ))
    (pass : scan cuts k H j lo a b m = true) : False := by
  induction k generalizing H j lo a b P m with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (tail j u H+1) (a*M/b)) &&
      (discard j u (a*M/b-tail j u H) (decreasing l)).all (fun n =>
      (skip m n || cuts.contains (n, a*n-b, b*(n-1), left j n, false, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)) false))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    simp only [Bool.and_eq_true_iff,Nat.ble_eq] at check
    obtain ⟨⟨hu,_⟩,low⟩ := check
    have small : u < 64 * (max lo (b/a)+1) := by
      have pos := s.pos.1
      have high : b < (max lo (b/a)+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [mul_assoc]
      omega
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (by have := s.high p (Or.inl hp); omega) (out p hp) (s.even hp) sup (s.lower hp) le small

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold out hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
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
    have retained : p+1 ∈ discard j u (a*M/b-tail j u H) (decreasing l) := by
      apply discard_mem (sorted_decreasing l) ((mem_decreasing _ _).mpr mem)
      have lb := s.threshold out hu ((decreasing l).filter (fun n => p+1 ≤ n)) (by
        intro r hr sp le
        exact List.mem_filter.mpr ⟨(mem_decreasing _ _).mpr (inside r hr sp le),
          decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩)
      exact Nat.sub_le_iff_le_add'.mpr lb
    have branch := List.all_eq_true.mp branches (p+1) retained
    rw [mk p hp first,Bool.false_or] at branch
    have next := s.remove hp first
    have miss : ∀ q ∈ P.erase p, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    have vac : First false (P.erase p) := fun _ _ _ => rfl
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next vac miss
    · exact ih next vac miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 e.2.2.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s mk out
  exact sound closed 38 s mk out pass

-- To keep kernel memory bounded, each listed state is checked in its own theorem.
private def entry0 : Entry := (2096894,364259803071769849312047724781738693514610439805159866042765539440339574488749265,1836977005666532225586268625936881456752806943059680168405127547708173087503198638232785,0,false,[2096893,524287,499423,131071,24481,1663,1213,751,127])
private def entry1 : Entry := (308102,2254403312010181914181605590689534030917579814984060278843419175,983187726253692502206426636260168212262861260997026304370180175735335,0,false,[308101,131071,24481,15607,8191,1663,751])
private def entry2 : Entry := (15608,53717043358576872216640762863057456977716654646565,994506380217782039868479726467096042097383313474594085,0,false,[15607,12241,8191,1663,1213,751,127])
private def entry3 : Entry := (15584,935176194323562017996898009728448440025,15001024824967136699498876139336321046128345,0,false,[15583,12241,751,607,127,13])
private def entry4 : Entry := (12242,34973750324383737238251525259849630905,7885092366123712809189199413290368073467065,0,false,[12241,8191,751,607,487,127,13])
private def entry5 : Entry := (6122,16371699557704019853298730465175,78641712327515116352707722252318615,0,false,[6121,751,607,487,127,13])
private def entry6 : Entry := (1532,2929506979586940484721955,4197273332961958680959130915,0,false,[1531,751,607,487,127,13])
private def entry7 : Entry := (608,35395023672307665,7495889281388244945,0,false,[607,383,127,61,47,13])
private def entry8 : Entry := (388112,194355450609042868430728717514981885625,44792224664832320597337223251428079326840505,0,false,[388111,155383,8191,1663,751,61])
private def entry9 : Entry := (573764,60669664956170154862070819177312880933576195,29285417481496664142665441639764359918169277701635,0,false,[573763,524287,131071,19423,8191,1663,127,61])
private def entry10 : Entry := (1048448,5902175388302659600754657281423438103433527651505,20769273917561374886766509198031357211150316138438028465,0,false,[1048447,524287,388111,131071,19423,1663,751,61])
private def entry11 : Entry := (524288,24523615424851506685694207406701176312474575,19809560156652052880848063085717596799027815558095,0,false,[524287,388111,131071,19423,8191,1663,751,61])
private def entry12 : Entry := (388112,118841981836617007221604960087192196145,37783809548304750796506613907492645819995185,0,false,[388111,131071,19423,8191,1663,751,61])
private def entry13 : Entry := (499712,181007983641060446183479880919268910145,48648415667664444772946699635740954354181185,0,false,[499711,131071,19423,8191,1663,751,191,127])
private def entry14 : Entry := (155384,798136392552992281219547084716215,115410860977484071817952140628397750455,0,false,[155383,8191,1663,751,191,127,61])
private def entry15 : Entry := (131072,557043026921536191414649828244415,97353101427954247100717614052404198335,0,false,[131071,19423,8191,1663,751,191,127,61])
private def entry16 : Entry := (524288,618597469399405820829518409882525,328425120680228758425192369595221924765,0,false,[524287,16381,1663,751,607,191,127,61])
private def entry17 : Entry := (1952,1509454218975627048705,5477154135658103225579265,0,false,[1951,751,607,191,127,13])
private def entry18 : Entry := (608,122777845484619735,1820483376728173316055,0,false,[607,487,191,127,47,13])
private def entry19 : Entry := (608,7911755594132625,3738158884452101265,0,false,[607,191,127,61,47,13])
private def entry20 : Entry := (24572,23180666595799531665282136356268790775,433045020741707506048212592553009845883895,0,false,[24571,8191,6007,4831,3301,61])
private def entry21 : Entry := (524288,7182106013430633126886304911072251264417555,3453348898884051952482866025610136885243267038995,0,false,[524287,154591,24571,8191,1951,751,127,13])
private def entry22 : Entry := (24572,445492800624159720504606997052595,42607608878557735570243418832271277235,0,false,[24571,8191,4831,1951,751,127,13])
private def entry23 : Entry := (8192,80488835870240195500735232625,1695670431503485154894666525604465,1,false,[8191,6007,4831,1951,127,13])
private def entry24 : Entry := (15608,162364881391699904665293067275,3010313542955547279084080392213515,1,false,[15607,8191,3301,751,151])
private def entry25 : Entry := (4832,11577621388837106702505,34462508742110014914123945,1,false,[4831,1951,751,127,13])
private def entry26 : Entry := (1048448,93759921855012994066620751214550762225,1010265390918689588255046783564872430437057265,0,false,[1048447,524287,6143,6007,1663,151,127,61])
private def entry27 : Entry := (190754,513524005115804812110591185107325943045,58119098190252155955710005701657783903059205,1,false,[190753,131071,9661,8191,1663,61])
private def entry28 : Entry := (1048448,5724890951334636225345101461334737258157765104094777625,9702453102347453033002100044959600679998209081168513993642265,0,false,[1048447,524287,499711,131071,115931,1663,751,127])
private def entry29 : Entry := (91622,2298682416966780299019575888182695,212978569021125405756002437841333517735,1,false,[91621,9661,8191,1663,127])
private def entry30 : Entry := (115932,3525364200268627806844690907784345,269488637814344849048789236325554578585,0,false,[115931,8191,1663,751,127,61])
private def entry31 : Entry := (131072,4289328091638021935535445387289445,304682485676514424180537164299684848485,1,false,[131071,9661,8191,1663,751,127,61])
private def entry32 : Entry := (499712,654839748044977702710294336473545039605,142009470187834505588320271882852840892260085,0,false,[499711,131071,9011,8191,4831,1663,127])
private def entry33 : Entry := (9012,30878376396013377568182238965,2168162280475969182992894930583285,0,false,[9011,8191,4831,1663,127,61])
private def entry34 : Entry := (8192,30125523090514337192203575,240612837695701829207956378935,1,false,[8191,4831,1663,751,127,61])
private def entry35 : Entry := (4832,7263280423333238229705,29375270137431550385539785,1,false,[4831,1663,751,127,61])
private def entry36 : Entry := (6008,10510874995979921408625,36526029334620435347948145,1,false,[6007,1663,151,127,61])
private def entry37 : Entry := (1524,2221588205530588395,5568682866243834291435,0,false,[1523,751,151,61,13])
private def entry38 : Entry := (1812,3332387347704427275,6621723355723955286795,0,false,[1811,751,127,61,13])
private def entry39 : Entry := (1952,3872359152927821175,7133618038110125215095,1,false,[1951,751,151,127,13])
private def entry40 : Entry := (1664,47009705592116475,4558409001170029794555,0,false,[1663,563,151,127,61])
private def entry41 : Entry := (4832,5355095509923979995,13242137032262425699035,0,false,[4831,563,127,61,13])
private def entry42 : Entry := (15584,23179794475199366981429055,2193248618781309588953455863615,0,false,[15583,8191,7247,127,47,13])
private def entry43 : Entry := (131072,621359332905834179818563728565,384227542127045337886239352228312245,0,false,[131071,24571,8191,487,151,127,47,13])
private def entry44 : Entry := (24572,27105752614766397299854155,2931445873816827047067920075595,0,false,[24571,8191,487,151,127,47,13])
private def entry45 : Entry := (524288,188666316672392806086843375,49190887629164440550211695516655,1,false,[524287,8191,4831,487,127,47,13])
private def entry46 : Entry := (8192,538808189190790079505,93824351222068143116674065,1,false,[8191,4831,487,127,47,13])
private def entry47 : Entry := (6144,2505350734607896335,14565390141796117466895,0,false,[6143,487,151,127,47,13])
private def entry48 : Entry := (4832,1464034951836695535,11454566136255419743215,1,false,[4831,487,127,47,13])
private def entry49 : Entry := (1524,12814643610996165,7415023789938527685,0,false,[1523,151,61,47,13])
private def entry50 : Entry := (488,793685810039025,2371054882271873265,1,false,[487,151,127,47,13])
private def entry51 : Entry := (752,3856941465881385,3656390588472642345,1,false,[751,151,127,61,13])
private def entry52 : Entry := (282,49103331944265,9060288316335945,0,false,[281,127,61,19,13])
private def entry53 : Entry := (192,23141730604815,6158416613594895,0,false,[191,127,61,47,19,13])
private def entry54 : Entry := (152,11603241120615,4868695856821095,1,false,[151,127,61,47,13])
private def entry55 : Entry := (16382,2933665113218758933396597453525759714693035,279229234312322243496577759431919282436943155115,0,false,[16381,6121,6007,1951,823,19])
private def entry56 : Entry := (391712,29628882473526664893933420371685798040438414012438961396745,12222531135900146888696912716604066610573007967570576218330438665,0,false,[391711,155383,131071,8191,6007,103,61])
private def entry57 : Entry := (155384,155297292505672138143970093688629173102984233373168855,31202930568455179682717392967274512614077746010631757133015,0,false,[155383,131071,12241,8191,6007,103,61])
private def entry58 : Entry := (131072,2291808162151783341283406908278181623612396978465,200813026962120564558010805347267800300404458728636705,0,false,[131071,19423,12241,8191,6007,103,61])
private def entry59 : Entry := (19424,29174054418991888232304634110489829560499935,1532093498654321433101226093851941316541450501855,0,false,[19423,12241,8191,6007,103,61])
private def entry60 : Entry := (15608,688148480490972339656876195925649485,10472323565814455672029334924501075028045,0,false,[15607,8191,6007,1531,607,103])
private def entry61 : Entry := (3062,12921720451973487592659585,21396124888619787204463090305,0,false,[3061,751,607,103,61])
private def entry62 : Entry := (1532,6502819674255800756445,6989913390597774323575005,0,false,[1531,751,607,103,61])
private def entry63 : Entry := (752,7224808403475008775,4565586799867912686855,0,false,[751,607,383,103,61])
private def entry64 : Entry := (15584,27762113950156961539856915156505,2191106014284606197036182594257866265,0,false,[15583,8191,3061,751,103,19])
private def entry65 : Entry := (15584,13821066082948401453343974885,578560547461603394798860295480805,0,false,[15583,8191,1531,607,103,47])
private def entry66 : Entry := (13184,5974750840318503856772082885,489454129319535234141909470276805,0,false,[13183,8191,1531,607,487,47])
private def entry67 : Entry := (608,2554201962999015615,2960640175147368147135,0,false,[607,487,383,103,47])
private def entry68 : Entry := (608,17691691062409065,6079343275456608105,0,false,[607,383,103,61,47])
private def entry69 : Entry := (131072,14105503648775430975761597627955,2060856019337452931511639930131480115,0,false,[131071,16381,6143,4831,103,61,47])
private def entry70 : Entry := (6144,23152575877498598895,117182754399048577644015,0,false,[6143,4831,103,61,47])
private def entry71 : Entry := (4832,6873111099908625,19075818720339993105,1,false,[4831,103,61,47])
private def entry72 : Entry := (152,2239598188815,3948627348445455,1,false,[151,103,61,47])
private def entry73 : Entry := (228,16434322278075,5936015947663035,0,false,[227,103,61,47])
private def entry74 : Entry := (384,45570861198135,10015392546057015,0,false,[383,103,61,47,19])
private def entry75 : Entry := (104,186772685385,26149849989705,1,false,[103,61,47,19])
private def entry76 : Entry := (114,229143331935,28688670377055,0,false,[113,61,47,13])
private def entry77 : Entry := (62,4237064655,253882038735,1,false,[61,47,19,13])
private def entry78 : Entry := (3968,339998664300095576802195,15671707652631222343209124755,0,false,[3967,1531,823,191,127,37])
private def entry79 : Entry := (824,2390098846160787255,2580351856544648533815,0,false,[823,383,191,127,37,31])
private def entry80 : Entry := (3062,63723337984975548825265275,82289313916725201944548795515,0,false,[3061,1523,991,73,13])
private def entry81 : Entry := (1532,30998730308488029525,17651442751323912562005,1,false,[1531,991,127,73,13])
private def entry82 : Entry := (1532,19681784619852633075,13554740599149846074355,0,false,[1531,761,73,31,13])
private def entry83 : Entry := (12242,21480059867405247061737624522121105987425,243827719561523843139436767569353430503348065,0,false,[12241,8191,3301,2971,73])
private def entry84 : Entry := (12242,7476050716997508478060326623824655765175,386290029546924584230340233013136897642942135,0,false,[12241,9343,8191,1663,743,127])
private def entry85 : Entry := (8192,702704930037344046953999076245625,3377615834879170209417851206884737145,0,false,[8191,6121,1663,743,127,73])
private def entry86 : Entry := (744,17911369755010935,8644107855239063415,0,false,[743,383,127,73,13])
private def entry87 : Entry := (24572,51580935863716258000693533037463865,2640266473316075955693449037244947925305,0,false,[24571,9931,9343,8191,3967,127])
private def entry88 : Entry := (9932,1923512836045492047857677605,11501078830906289226752823227685,0,false,[9931,8191,6143,3967,127,73])
private def entry89 : Entry := (16382,12168236361547531314844706808135,150495482236084916291545023917334855,0,false,[16381,7933,6143,191,127,73,13])
private def entry90 : Entry := (7934,296046430499660154454125,1121620986363466119568081005,0,false,[7933,6143,191,127,73,13])
private def entry91 : Entry := (4584,35291250429746648265,105481917088986804163785,0,false,[4583,3967,127,73,13])
private def entry92 : Entry := (6144,55134001477099567665,141386737219647815399985,0,false,[6143,3967,191,127,73,13])
private def entry93 : Entry := (52814,141942660990218423927476844691321915,14217096820322610696538409221832433857595,1,false,[52813,16381,3967,191,73])
private def entry94 : Entry := (3968,18984579376729697835,75975520032892306468395,1,false,[3967,3301,191,73])
private def entry95 : Entry := (1048574,3520558408092537687546103270470563580053332375785,7028035481592901756271974609091546615223285425949325545,1,false,[1048573,1048447,131071,63487,18541,1663,191])
private def entry96 : Entry := (524288,15396309436736416880398327930617441315,6392765785514142849892408053495493890780195,1,false,[524287,131071,63487,18541,8191,1663,191])
private def entry97 : Entry := (776222,4413064518688252756724675704903155699978227651999765925,3456858312485117696170573369979259158824787353071395840267685,1,false,[776221,524287,507901,131071,16381,1663,73])
private def entry98 : Entry := (388112,9430683476942802935078902172419640439814695,4060610660055925842502256004245979103970731178535,1,false,[388111,253951,242797,131071,16381])
private def entry99 : Entry := (65011448,3742464405626632649119168885012527039013586221920170205732483639096765,251132958582197942105624118007466396560065742470400364753864619559857516262845,1,false,[65011447,33554167,524287,149503,16381,1663,191,127])
private def entry100 : Entry := (33554168,61744768567570894250558224077748442439924114251117442503502584223765,129593801683489519200654958888030146670214835662173162238141455552280102836245,1,false,[33554167,33548287,8126431,524287,149503,1663,191,127])
private def entry101 : Entry := (137437872128,5181325047145006465597741719158901410965794889519803795670863983796876391515315,570062861604288759030498885177579751157725057992551614722053091369304895619745763336160435,1,false,[137437872127,2147483647,16777183,8126431,149503,16381,1663,191,127])
private def entry102 : Entry := (33548288,116944384619151886789919948638148214080350523165620819995361875,3862226759600067532615396439078047941712122838936015375918628990321235,1,false,[33548287,8126431,4194271,524287,149503,1663,191,127])
private def entry103 : Entry := (33554168,116985059258480767820797741261042393598534352800832871308189675,3862903691133008347062696789497184958213062731404830364010581391302635,1,false,[33554167,8126431,524287,149503,16381,1663,191,127])
private def entry104 : Entry := (8126432,6917455668177046067651806614656380643508441362593760685,115124410364084089676930343390649064785695998097787090468095405,1,false,[8126431,4194271,524287,149503,16381,1663,191,127])
private def entry105 : Entry := (8126432,457362936629044163830460007540773803739196585336384525,93483078389411644253733707935841668260256311842844566271306765,1,false,[8126431,3405823,524287,149503,131071,16381,191,127])
private def entry106 : Entry := (3405824,1471857087835979287321513762877666848683365998995,11503583601388068667996283723548710160740466736608551315,1,false,[3405823,524287,253951,149503,131071,16381,191,127])
private def entry107 : Entry := (4194272,2594511193908311433242393811337999960066167159795,14166663122357661029415046210402705047971981562113440755,1,false,[4194271,524287,253951,149503,16381,1663,191,127])
private def entry108 : Entry := (524288,1423878437223928713017066500847656549807725,3377622266743770497761123735305302172408979191405,1,false,[524287,253951,149503,131071,16381,1663,191,127])
private def entry109 : Entry := (388112,36331605202863542395780303181711379555,9845732094636570823940725958333089486703715,1,false,[388111,149503,131071,16381,1663,31])
private def entry110 : Entry := (253952,388585729563960006581360581254765,43091546660417848654037599030233898605,1,false,[253951,131071,16381,1663,191,127,73])
private def entry111 : Entry := (223088,320736481884831075238884926804925,37854404471069759924880334611235197885,1,false,[223087,131071,16381,1663,127,31])
private def entry112 : Entry := (242798,364065560155814461603587983738775,41198885826436881129250788269168854935,1,false,[242797,131071,16381,191,127,31])
private def entry113 : Entry := (149504,158974589673159766143993514251885,25368340744365840761897307621616211565,1,false,[149503,131071,16381,1663,191,127,31])
private def entry114 : Entry := (63488,397287913759179910605412755,82190258727977778753181436844435,1,false,[63487,16381,1663,191,127,73])
private def entry115 : Entry := (74168,681898564418915247265541355,96016584798115014361793873177835,1,false,[74167,16381,1663,191,31])
private def entry116 : Entry := (131072,2198329694113819703942316435,169684492915632734874198562046355,1,false,[131071,16381,1663,191,127,73,31])
private def entry117 : Entry := (16382,26648937327690574593645,1294599819301239289195921005,1,false,[16381,1663,191,127,73,31])
private def entry118 : Entry := (8192,6450952906245368625,79030573182421054221105,1,false,[8191,1663,191,127,73,31])
private def entry119 : Entry := (524288,4690307556103796211627463905,4856121600013888723354002185917665,0,false,[524287,131071,8191,1487,191,127,73,13])
private def entry120 : Entry := (1488,1143740336163615,8627340225820216095,0,false,[1487,191,127,73,13])
private def entry121 : Entry := (3302,9611003634087765,19151883043330553685,1,false,[3301,191,73,31])
private def entry122 : Entry := (1524,1311778637555715,8836206566189770755,0,false,[1523,191,73,31,13])
private def entry123 : Entry := (192,4667730594225,5801842788043185,1,false,[191,127,73,31,13])
private def entry124 : Entry := (384,39711601439985,11634061716337905,1,false,[383,127,73,31,13])
private def entry125 : Entry := (131072,15976982141372888595748289053227569792092467675,7176740033196018490133565034580565246454566297006555,1,false,[131071,16381,13183,12241,9343,31])
private def entry126 : Entry := (253952,262291955165560804499592471023706297888845409225,73152790644268072510607853030198782782457034936232905,0,false,[253951,131071,13183,12241,8191,6143,73])
private def entry127 : Entry := (131072,2167144335599454808291475555092006201717815,288058683148591942975644329143018861049797145655,0,false,[131071,13183,12241,8191,6143,73,31])
private def entry128 : Entry := (24482,204700129633827460689011313329533591575,4081212986754030601880633201699092457562135,0,false,[24481,8191,6143,103,73,31])
private def entry129 : Entry := (16382,81817307775135432277768564258480026075,2730866792043534793897579856910781158748635,0,false,[16381,12241,6143,103,73,31])
private def entry130 : Entry := (9344,8355457997611279549929839067425145,127241727579952036658685669797787363705,0,false,[9343,8191,6143,6121,103,31])
private def entry131 : Entry := (6144,490036942355904908982979065,1662670847661080735472877537785,0,false,[6143,6121,103,73,31])
private def entry132 : Entry := (524288,30502463869479676040398536759950509686934605,7318161998765810042647497970834368474620906196045,1,false,[524287,131071,9343,8191,7933,3061,103])
private def entry133 : Entry := (126944,265146580271900236851154724330178910005,18288330486561730023587472236170189758568245,1,false,[126943,16381,6121,103,73])
private def entry134 : Entry := (16382,3223577661316586347468069908859755,144067262366272500441831942180113828715,1,false,[16381,6121,3967,103,73])
private def entry135 : Entry := (9344,987789560578702030075330032135,10031694921977843479539657693721095,1,false,[9343,6121,3967,103])
private def entry136 : Entry := (7934,337842955824478510036559565,1391563542344345546572325988045,1,false,[7933,3061,103,73])
private def entry137 : Entry := (6122,220623069053610027094920825,1073712396658230063099610156665,1,false,[6121,3967,103,73])
private def entry138 : Entry := (6122,123811522657304633220615,270661052850574757524479495,1,false,[6121,103,73,31])
private def entry139 : Entry := (4944,91479067173603349077825,218571734069660353936203585,0,false,[4943,3061,73,31])
private def entry140 : Entry := (1685504,129362568952068575821040026056392175129603268275,32130257992858038339464314147135009364916528744713084595,1,false,[1685503,1048573,1048447,131071,3967,383,73])
private def entry141 : Entry := (1568768,26054250634647691929020653928088691151345775,28519667456261450640717350772323978058759342004335,1,false,[1568767,1048447,524287,131071,3967,823,73])
private def entry142 : Entry := (1048574,11386549309882558077692293948642226892798285,19062711839052222594361632193555875821589477292365,1,false,[1048573,1048447,131071,3967,823,383,73])
private def entry143 : Entry := (786432,16816713745421352658509306323129421585,13636413289253090486619839493945923096366865,0,false,[786431,524287,131071,8191,3967,823,383,73])
private def entry144 : Entry := (1048448,28196598432056374835788878724949661585,18179670694412523109370193771493139554031505,1,false,[1048447,524287,131071,3967,823,383,73])
private def entry145 : Entry := (524288,43432022039245779560330561499375,17339618210946784252680577817947058415,1,false,[524287,131071,8191,3967,823,383,73])
private def entry146 : Entry := (126944,133378802134472325560811825,32031154062967299040962283847985,1,false,[126943,8191,823,383,73])
private def entry147 : Entry := (131072,145921291749324318337224465,33072760169423968652056178806545,1,false,[131071,8191,3967,823,383,73])
private def entry148 : Entry := (3968,4131322921851121425,30805403573756907843345,1,false,[3967,823,383,73])
private def entry149 : Entry := (744,1791017667227295,7010575662123019935,0,false,[743,383,103,73])
private def entry150 : Entry := (1532,13681467980603475,14445748773499789395,1,false,[1531,103,73,31])
private def entry151 : Entry := (104,103450966775,24635767290615,2,false,[103,73,31])
private def entry152 : Entry := (1048574,28447847332145358938772588685143976845,106009272571212709049985542604828663339166605,1,false,[1048573,131071,16381,887,487,127,13])
private def entry153 : Entry := (262112,1400433904834447013713290405,366830458997604027575492768179365,1,false,[262111,15583,887,127,13])
private def entry154 : Entry := (16382,15828184612022485075665,1471192429842158196158711505,1,false,[16381,887,487,127,13])
private def entry155 : Entry := (8192,6448485490725136485,89810904697036700821605,1,false,[8191,887,487,127,13])
private def entry156 : Entry := (1524,12501474220210215,18826449721136019495,1,false,[1523,487,37,13])
private def entry157 : Entry := (1152,6432577648927875,14227999756419933315,0,false,[1151,487,127,37,13])
private def entry158 : Entry := (3302,21853382784479438595,72417926236916513548035,1,false,[3301,1951,443])
private def entry159 : Entry := (1664,9646387697621415,18699738772913068455,1,false,[1663,443,127,61])
private def entry160 : Entry := (499424,25778738076992887213169879376877295092718575284001905,11527593412523255668498221565075545248534917473796710341745,1,false,[499423,262111,131071,98047,75181,13])
private def entry161 : Entry := (262112,97833827221096367396581578096823639152267476655,23081823249075944977500478682550754067263456976944815,1,false,[262111,131071,98047,75181,15607,13])
private def entry162 : Entry := (75182,177354128649503720183596031945265,6852419479487841889884726215842474545,1,false,[75181,15607,8191,383,13])
private def entry163 : Entry := (16382,188294390453769279290735655,39718457524524041970270613011495,1,false,[16381,15607,383,127,37,13])
private def entry164 : Entry := (262112,733236955455957056256676378703293067662455,155660930687817512903581229488483106178090505335,1,false,[262111,131071,61561,1951,383,127])
private def entry165 : Entry := (249728,670534968734097601751524354709299821444375,148306394000544059749009502449231129775308963095,1,false,[249727,131071,61561,8191,383,127])
private def entry166 : Entry := (131072,29510442659506347142409597782336890994905,73118371404537695885337984883700144273810260185,1,false,[131071,123121,8191,1951,383,127])
private def entry167 : Entry := (123122,4481228650429025370677359093530099495,557853159009526866243013213324840310013735,1,false,[123121,8191,1951,383,127])
private def entry168 : Entry := (61562,73197015371288620686091294302615,4530934276114772185435573243596464535,1,false,[61561,8191,1951,383,127])
private def entry169 : Entry := (98048,1896077365045400807817644055,143138370954032795499339659118615,1,false,[98047,9397,8191,1951,13])
private def entry170 : Entry := (15608,159501930235551862156275,2424666230665041326553361395,1,false,[15607,8191,383,127,37,13])
private def entry171 : Entry := (15392,155144571134540462125755,2391108986747334597102760635,1,false,[15391,8191,1951,383,127])
private def entry172 : Entry := (8192,20172958800978703845,155357610730123747456485,1,false,[8191,1951,383,127,37,13])
private def entry173 : Entry := (6144,10388002255107005925,116513466330747183570405,0,false,[6143,1951,383,127,37,13])
private def entry174 : Entry := (4194272,183813247958544636813857462825741045283874957738125,589966395058950019535733422056881146757097593450576789645,1,false,[4194271,1568767,524287,262111,37591,1663,61])
private def entry175 : Entry := (4811648,11727343324336389196868640801050940580823216564295,452381432013726288914189856089175541725431992915757246535,1,false,[4811647,1048573,262111,131071,1663,383,61])
private def entry176 : Entry := (1048574,21976949318004303689303269065825061578164025,94018000907740382641160055192988085311626557998905,1,false,[1048573,262111,131071,37591,1663,383,61])
private def entry177 : Entry := (524288,106468173529889951825512197663179248365,89662809272926522656181358086645455596917485,1,false,[524287,262111,131071,37591,1663,383,61])
private def entry178 : Entry := (499712,1600481893129121082288264626484915,326044527210849438753272051552917567155,1,false,[499711,131071,37591,8191,1663,383])
private def entry179 : Entry := (131072,4508493037995459261854411085,652466179873665856371526845622605,1,false,[131071,37591,8191,1663,383,61])
private def entry180 : Entry := (25100288,664840546567683198148087624220823303537780465,29913102222992214006049292774098935912948945458783985,1,false,[25100287,2096893,131071,31231,1663,127,37])
private def entry181 : Entry := (131072,809184696741900781771626885,542075796430913206893648876476805,1,false,[131071,31231,8191,1663,383,127,37])
private def entry182 : Entry := (36768,67886763637362029232795,4868842303530059807895585435,0,false,[36767,8191,1663,127,61,37])
private def entry183 : Entry := (31232,37726794179990983337595,4135741670017877386253624955,1,false,[31231,8191,1663,383,127,37])
private def entry184 : Entry := (37592,72375892039253962364595,4977959883373636093197784755,1,false,[37591,8191,1663,383,61])
private def entry185 : Entry := (8192,5447971361519336325,132424247382980928764805,1,false,[8191,1663,383,127,61,37])
private def entry186 : Entry := (30782,98352776556621251160405,7051200954890214994715552085,1,false,[30781,1531,127,61])
private def entry187 : Entry := (15392,10637034171398647545,229076409307371917569785,1,false,[15391,1531,127,61])
private def entry188 : Entry := (1664,2638551530529915,16167042776581727355,1,false,[1663,383,127,61,37])
private def entry189 : Entry := (1952,4777810813413915,18966867382508087835,1,false,[1951,383,127,37,13])
private def entry190 : Entry := (2298,7347893146323165,22330545554905729245,0,false,[2297,127,61,37,13])
private def entry191 : Entry := (1532,1658057692541415,14883789832198812135,1,false,[1531,127,61,37,13])
private def entry192 : Entry := (37592,31523597276455435125,2430640658109774912093045,1,false,[37591,8191,311,61])
private def entry193 : Entry := (444,12554668894425,11244581342701785,1,false,[443,127,61,13])
private def entry194 : Entry := (488,16314238094845,12361424636333565,2,false,[487,127,37,13])
private def entry195 : Entry := (384,7427983621125,9721613215022085,1,false,[383,127,61,37,13])
private def entry196 : Entry := (312,1275961293165,7894051461806445,1,false,[311,127,61,37])
private def entry197 : Entry := (1048574,742512615756161381994471487627102119070988611273995,1244246101018013648576049030401028535454230320597093762315,1,false,[1048573,1048447,786271,131071,823,61,37])
private def entry198 : Entry := (974432,1629979382476365071816200122251341324226338695,1102839285759543291585073381981556319625324788391815,1,false,[974431,786271,524287,131071,8191,61])
private def entry199 : Entry := (786272,2834222493209987556937423785572940447705,1131777710027229523265447611972070182111739865,1,false,[786271,524287,131071,8191,823,61,37])
private def entry200 : Entry := (974432,3856933985951613774847743962893030873305,1402619816525782194160885218940487846588930265,1,false,[974431,524287,131071,24571,8191,61])
private def entry201 : Entry := (524288,1276674633090725179150533107358414978105,719296236609790889274181664624760626772753465,1,false,[524287,499711,131071,24571,8191,823,37])
private def entry202 : Entry := (262112,1344420394106218578151078124919975,719623001869703747428712013491069590695,1,false,[262111,131071,24571,823,61,37])
private def entry203 : Entry := (524288,5435328936764595120696854683886535,1439424460557784177803133540435893199815,1,false,[524287,131071,24571,8191,823,61,37])
private def entry204 : Entry := (131072,15603672886375475034121264185,2745489513487429933992514673138745,1,false,[131071,24571,8191,823,61,37])
private def entry205 : Entry := (131072,594745541445220693029645,89800668404129970963435598605,1,false,[131071,8191,4937,61,37])
private def entry206 : Entry := (6144,18325055493814875,104076677254260898395,1,false,[6143,823,61,37])
private def entry207 : Entry := (824,5740132875685,16942320894393765,2,false,[823,61,37])
private def entry208 : Entry := (128,85444754555,25382802127995,2,false,[127,61,37,13])
private def entry209 : Entry := (192,228099423675,38174135483835,1,false,[191,61,37,13])
private def entry210 : Entry := (30782,1867832425733882811050746175816083856240475,59810924917277222637113382272599567624576511835,0,false,[30781,12241,8191,991,751])
private def entry211 : Entry := (992,64715329216767465,43895119093297898985,0,false,[991,751,383,37,13])
private def entry212 : Entry := (384,224558389305,58979710998585,0,false,[383,47,37,31,13])
private def entry213 : Entry := (74,3294549745,239182206705,2,false,[73,31,13])
private def entry214 : Entry := (62,2228979205,199864583685,2,false,[61,37,13])
private def entry215 : Entry := (104,5958476095,337476264255,2,false,[103,37,31])
private def entry216 : Entry := (38,88797545,3276468585,2,false,[37,31,13])
private def entry217 : Entry := (17,19273,150345,2,true,[5,13])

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
  apply exclude entry4 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block5 : excluded entry5 := by
  apply exclude entry5 [entry3,entry4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block3,block4,by simp⟩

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
  apply exclude entry7 [entry2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block2,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block8 : excluded entry8 := by
  apply exclude entry8 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block9 : excluded entry9 := by
  apply exclude entry9 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block10 : excluded entry10 := by
  apply exclude entry10 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block11 : excluded entry11 := by
  apply exclude entry11 [entry10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block10,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block12 : excluded entry12 := by
  apply exclude entry12 [entry11]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block11,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block13 : excluded entry13 := by
  apply exclude entry13 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block14 : excluded entry14 := by
  apply exclude entry14 [entry8]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block8,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block15 : excluded entry15 := by
  apply exclude entry15 [entry9,entry12,entry13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block9,block12,block13,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block16 : excluded entry16 := by
  apply exclude entry16 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block17 : excluded entry17 := by
  apply exclude entry17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block18 : excluded entry18 := by
  apply exclude entry18 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block19 : excluded entry19 := by
  apply exclude entry19 [entry16,entry14,entry15,entry17]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block16,block14,block15,block17,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block20 : excluded entry20 := by
  apply exclude entry20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block21 : excluded entry21 := by
  apply exclude entry21 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block22 : excluded entry22 := by
  apply exclude entry22 [entry21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block21,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block23 : excluded entry23 := by
  apply exclude entry23 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block24 : excluded entry24 := by
  apply exclude entry24 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block25 : excluded entry25 := by
  apply exclude entry25 [entry22,entry23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block22,block23,by simp⟩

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
  apply exclude entry28 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block29 : excluded entry29 := by
  apply exclude entry29 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block30 : excluded entry30 := by
  apply exclude entry30 [entry28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block28,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block31 : excluded entry31 := by
  apply exclude entry31 [entry27]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block27,by simp⟩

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
  apply exclude entry34 [entry29,entry30,entry31,entry33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block29,block30,block31,block33,by simp⟩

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
  apply exclude entry36 [entry26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block26,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block37 : excluded entry37 := by
  apply exclude entry37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block38 : excluded entry38 := by
  apply exclude entry38 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block39 : excluded entry39 := by
  apply exclude entry39 [entry24,entry25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block24,block25,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block40 : excluded entry40 := by
  apply exclude entry40 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block41 : excluded entry41 := by
  apply exclude entry41 []
  · decide +kernel
  · simp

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
  apply exclude entry44 [entry43]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block43,by simp⟩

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
  apply exclude entry47 [entry44]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block44,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block48 : excluded entry48 := by
  apply exclude entry48 [entry46]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block46,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block49 : excluded entry49 := by
  apply exclude entry49 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block50 : excluded entry50 := by
  apply exclude entry50 [entry42,entry47,entry48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block42,block47,block48,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block51 : excluded entry51 := by
  apply exclude entry51 [entry20,entry35,entry36,entry37,entry38,entry39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block20,block35,block36,block37,block38,block39,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block52 : excluded entry52 := by
  apply exclude entry52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block53 : excluded entry53 := by
  apply exclude entry53 [entry18,entry19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block18,block19,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block54 : excluded entry54 := by
  apply exclude entry54 [entry40,entry41,entry49,entry50,entry51]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block40,block41,block49,block50,block51,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block55 : excluded entry55 := by
  apply exclude entry55 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block56 : excluded entry56 := by
  apply exclude entry56 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block57 : excluded entry57 := by
  apply exclude entry57 [entry56]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block56,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block58 : excluded entry58 := by
  apply exclude entry58 [entry57]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block57,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block59 : excluded entry59 := by
  apply exclude entry59 [entry58]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block58,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block60 : excluded entry60 := by
  apply exclude entry60 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block61 : excluded entry61 := by
  apply exclude entry61 [entry59]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block59,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block62 : excluded entry62 := by
  apply exclude entry62 [entry60,entry61]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block60,block61,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block63 : excluded entry63 := by
  apply exclude entry63 [entry62]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block62,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block64 : excluded entry64 := by
  apply exclude entry64 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block65 : excluded entry65 := by
  apply exclude entry65 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block66 : excluded entry66 := by
  apply exclude entry66 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block67 : excluded entry67 := by
  apply exclude entry67 [entry65,entry66]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block65,block66,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block68 : excluded entry68 := by
  apply exclude entry68 [entry63]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block63,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block69 : excluded entry69 := by
  apply exclude entry69 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block70 : excluded entry70 := by
  apply exclude entry70 [entry69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block69,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block71 : excluded entry71 := by
  apply exclude entry71 [entry70]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block70,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block72 : excluded entry72 := by
  apply exclude entry72 [entry71]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block71,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block73 : excluded entry73 := by
  apply exclude entry73 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block74 : excluded entry74 := by
  apply exclude entry74 [entry55,entry64,entry67,entry68]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block55,block64,block67,block68,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block75 : excluded entry75 := by
  apply exclude entry75 [entry72,entry73,entry74]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block72,block73,block74,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block76 : excluded entry76 := by
  apply exclude entry76 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block77 : excluded entry77 := by
  apply exclude entry77 [entry6,entry7,entry52,entry53,entry54,entry75,entry76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block6,block7,block52,block53,block54,block75,block76,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block78 : excluded entry78 := by
  apply exclude entry78 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block79 : excluded entry79 := by
  apply exclude entry79 [entry78]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block78,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block80 : excluded entry80 := by
  apply exclude entry80 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block81 : excluded entry81 := by
  apply exclude entry81 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block82 : excluded entry82 := by
  apply exclude entry82 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block83 : excluded entry83 := by
  apply exclude entry83 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block84 : excluded entry84 := by
  apply exclude entry84 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block85 : excluded entry85 := by
  apply exclude entry85 [entry84]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block84,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block86 : excluded entry86 := by
  apply exclude entry86 [entry85,entry83]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block85,block83,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block87 : excluded entry87 := by
  apply exclude entry87 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block88 : excluded entry88 := by
  apply exclude entry88 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block89 : excluded entry89 := by
  apply exclude entry89 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block90 : excluded entry90 := by
  apply exclude entry90 [entry89]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block89,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block91 : excluded entry91 := by
  apply exclude entry91 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block92 : excluded entry92 := by
  apply exclude entry92 [entry87,entry88,entry90]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block87,block88,block90,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block93 : excluded entry93 := by
  apply exclude entry93 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block94 : excluded entry94 := by
  apply exclude entry94 [entry93]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block93,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block95 : excluded entry95 := by
  apply exclude entry95 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block96 : excluded entry96 := by
  apply exclude entry96 [entry95]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block95,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block97 : excluded entry97 := by
  apply exclude entry97 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block98 : excluded entry98 := by
  apply exclude entry98 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block99 : excluded entry99 := by
  apply exclude entry99 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block100 : excluded entry100 := by
  apply exclude entry100 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block101 : excluded entry101 := by
  apply exclude entry101 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block102 : excluded entry102 := by
  apply exclude entry102 [entry100]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block100,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block103 : excluded entry103 := by
  apply exclude entry103 [entry99]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block99,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block104 : excluded entry104 := by
  apply exclude entry104 [entry101,entry102,entry103]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block101,block102,block103,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block105 : excluded entry105 := by
  apply exclude entry105 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block106 : excluded entry106 := by
  apply exclude entry106 [entry105]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block105,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block107 : excluded entry107 := by
  apply exclude entry107 [entry104]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block104,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block108 : excluded entry108 := by
  apply exclude entry108 [entry106,entry107]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block106,block107,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block109 : excluded entry109 := by
  apply exclude entry109 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block110 : excluded entry110 := by
  apply exclude entry110 [entry97]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block97,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block111 : excluded entry111 := by
  apply exclude entry111 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block112 : excluded entry112 := by
  apply exclude entry112 [entry98]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block98,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block113 : excluded entry113 := by
  apply exclude entry113 [entry108,entry109]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block108,block109,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block114 : excluded entry114 := by
  apply exclude entry114 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block115 : excluded entry115 := by
  apply exclude entry115 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block116 : excluded entry116 := by
  apply exclude entry116 [entry110,entry111,entry112,entry113]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block110,block111,block112,block113,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block117 : excluded entry117 := by
  apply exclude entry117 [entry114,entry115,entry116]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block114,block115,block116,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block118 : excluded entry118 := by
  apply exclude entry118 [entry96,entry117]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block96,block117,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block119 : excluded entry119 := by
  apply exclude entry119 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block120 : excluded entry120 := by
  apply exclude entry120 [entry119]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block119,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block121 : excluded entry121 := by
  apply exclude entry121 [entry94]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block94,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block122 : excluded entry122 := by
  apply exclude entry122 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block123 : excluded entry123 := by
  apply exclude entry123 [entry118,entry91,entry92,entry120,entry121,entry122]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block118,block91,block92,block120,block121,block122,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block124 : excluded entry124 := by
  apply exclude entry124 [entry82,entry80,entry81,entry86]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block82,block80,block81,block86,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block125 : excluded entry125 := by
  apply exclude entry125 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block126 : excluded entry126 := by
  apply exclude entry126 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block127 : excluded entry127 := by
  apply exclude entry127 [entry126]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block126,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block128 : excluded entry128 := by
  apply exclude entry128 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block129 : excluded entry129 := by
  apply exclude entry129 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block130 : excluded entry130 := by
  apply exclude entry130 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block131 : excluded entry131 := by
  apply exclude entry131 [entry127,entry128,entry129,entry130]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block127,block128,block129,block130,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block132 : excluded entry132 := by
  apply exclude entry132 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block133 : excluded entry133 := by
  apply exclude entry133 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block134 : excluded entry134 := by
  apply exclude entry134 [entry133]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block133,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block135 : excluded entry135 := by
  apply exclude entry135 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block136 : excluded entry136 := by
  apply exclude entry136 [entry132]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block132,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block137 : excluded entry137 := by
  apply exclude entry137 [entry134,entry135]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block134,block135,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block138 : excluded entry138 := by
  apply exclude entry138 [entry125,entry131]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block125,block131,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block139 : excluded entry139 := by
  apply exclude entry139 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block140 : excluded entry140 := by
  apply exclude entry140 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block141 : excluded entry141 := by
  apply exclude entry141 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block142 : excluded entry142 := by
  apply exclude entry142 [entry140]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block140,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block143 : excluded entry143 := by
  apply exclude entry143 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block144 : excluded entry144 := by
  apply exclude entry144 [entry141,entry142]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block141,block142,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block145 : excluded entry145 := by
  apply exclude entry145 [entry143,entry144]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block143,block144,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block146 : excluded entry146 := by
  apply exclude entry146 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block147 : excluded entry147 := by
  apply exclude entry147 [entry145]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block145,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block148 : excluded entry148 := by
  apply exclude entry148 [entry146,entry147]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block146,block147,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block149 : excluded entry149 := by
  apply exclude entry149 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block150 : excluded entry150 := by
  apply exclude entry150 [entry136,entry137,entry138,entry139]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block136,block137,block138,block139,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block151 : excluded entry151 := by
  apply exclude entry151 [entry148,entry149,entry150]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block148,block149,block150,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block152 : excluded entry152 := by
  apply exclude entry152 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block153 : excluded entry153 := by
  apply exclude entry153 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block154 : excluded entry154 := by
  apply exclude entry154 [entry152]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block152,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block155 : excluded entry155 := by
  apply exclude entry155 [entry153,entry154]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block153,block154,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block156 : excluded entry156 := by
  apply exclude entry156 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block157 : excluded entry157 := by
  apply exclude entry157 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block158 : excluded entry158 := by
  apply exclude entry158 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block159 : excluded entry159 := by
  apply exclude entry159 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block160 : excluded entry160 := by
  apply exclude entry160 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block161 : excluded entry161 := by
  apply exclude entry161 [entry160]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block160,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block162 : excluded entry162 := by
  apply exclude entry162 [entry161]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block161,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block163 : excluded entry163 := by
  apply exclude entry163 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block164 : excluded entry164 := by
  apply exclude entry164 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block165 : excluded entry165 := by
  apply exclude entry165 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block166 : excluded entry166 := by
  apply exclude entry166 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block167 : excluded entry167 := by
  apply exclude entry167 [entry166]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block166,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block168 : excluded entry168 := by
  apply exclude entry168 [entry164,entry165,entry167]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block164,block165,block167,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block169 : excluded entry169 := by
  apply exclude entry169 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block170 : excluded entry170 := by
  apply exclude entry170 [entry162,entry163]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block162,block163,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block171 : excluded entry171 := by
  apply exclude entry171 [entry168]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block168,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block172 : excluded entry172 := by
  apply exclude entry172 [entry169,entry170,entry171]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block169,block170,block171,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block173 : excluded entry173 := by
  apply exclude entry173 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block174 : excluded entry174 := by
  apply exclude entry174 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block175 : excluded entry175 := by
  apply exclude entry175 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block176 : excluded entry176 := by
  apply exclude entry176 [entry175]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block175,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block177 : excluded entry177 := by
  apply exclude entry177 [entry174,entry176]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block174,block176,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block178 : excluded entry178 := by
  apply exclude entry178 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block179 : excluded entry179 := by
  apply exclude entry179 [entry177,entry178]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block177,block178,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block180 : excluded entry180 := by
  apply exclude entry180 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block181 : excluded entry181 := by
  apply exclude entry181 [entry180]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block180,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block182 : excluded entry182 := by
  apply exclude entry182 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block183 : excluded entry183 := by
  apply exclude entry183 [entry181]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block181,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block184 : excluded entry184 := by
  apply exclude entry184 [entry179]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block179,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block185 : excluded entry185 := by
  apply exclude entry185 [entry182,entry183,entry184]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block182,block183,block184,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block186 : excluded entry186 := by
  apply exclude entry186 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block187 : excluded entry187 := by
  apply exclude entry187 [entry186]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block186,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block188 : excluded entry188 := by
  apply exclude entry188 [entry185]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block185,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block189 : excluded entry189 := by
  apply exclude entry189 [entry172,entry173]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block172,block173,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block190 : excluded entry190 := by
  apply exclude entry190 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block191 : excluded entry191 := by
  apply exclude entry191 [entry187]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block187,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block192 : excluded entry192 := by
  apply exclude entry192 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block193 : excluded entry193 := by
  apply exclude entry193 [entry158,entry159]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block158,block159,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block194 : excluded entry194 := by
  apply exclude entry194 [entry155,entry156,entry157]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block155,block156,block157,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block195 : excluded entry195 := by
  apply exclude entry195 [entry188,entry189,entry190,entry191]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block188,block189,block190,block191,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block196 : excluded entry196 := by
  apply exclude entry196 [entry192]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block192,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block197 : excluded entry197 := by
  apply exclude entry197 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block198 : excluded entry198 := by
  apply exclude entry198 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block199 : excluded entry199 := by
  apply exclude entry199 [entry197,entry198]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block197,block198,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block200 : excluded entry200 := by
  apply exclude entry200 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block201 : excluded entry201 := by
  apply exclude entry201 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block202 : excluded entry202 := by
  apply exclude entry202 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block203 : excluded entry203 := by
  apply exclude entry203 [entry199,entry200]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block199,block200,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block204 : excluded entry204 := by
  apply exclude entry204 [entry201,entry202,entry203]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block201,block202,block203,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block205 : excluded entry205 := by
  apply exclude entry205 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block206 : excluded entry206 := by
  apply exclude entry206 [entry204]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block204,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block207 : excluded entry207 := by
  apply exclude entry207 [entry205,entry206]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block205,block206,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block208 : excluded entry208 := by
  apply exclude entry208 [entry193,entry194,entry195,entry196]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block193,block194,block195,block196,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block209 : excluded entry209 := by
  apply exclude entry209 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block210 : excluded entry210 := by
  apply exclude entry210 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block211 : excluded entry211 := by
  apply exclude entry211 [entry210]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block210,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block212 : excluded entry212 := by
  apply exclude entry212 [entry211]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block211,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block213 : excluded entry213 := by
  apply exclude entry213 [entry123,entry124,entry151]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block123,block124,block151,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block214 : excluded entry214 := by
  apply exclude entry214 [entry207,entry208,entry209]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block207,block208,block209,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block215 : excluded entry215 := by
  apply exclude entry215 [entry79]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block79,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block216 : excluded entry216 := by
  apply exclude entry216 [entry212,entry213,entry214,entry215]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block212,block213,block214,block215,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block217 : excluded entry217 := by
  apply exclude entry217 [entry77,entry216]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block77,block216,by simp⟩

private def baseSet : Finset ℕ := {5,7,11,13,23,43,137,257,547}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 17 ≤ p ∧ p ∉ baseSet)
    (ban : ∀ p ∈ X, ¬257 ∣ p+1)
    (balance : (2^a + 1)*131072*(∏ p ∈ X, (p+1)) = 2^a*150345*(∏ p ∈ X, p)) :
    State 2 [5,13] 17 19273 150345 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 2 else if c ∈ X ∨ c ∈ [5,13] then 1 else 0 := by
    by_cases sev : c = 257
    · subst c
      rw [sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (ban p hp))]
      exact Nat.zero_le _
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*150345 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*150345*(∏ q ∈ X,q) := balance ▸ dvd_mul_left _ _
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr np)
      (mul_ne_zero nz (prod_ne_zero_iff.mpr pp))).mpr div c
    rw [Nat.factorization_prod np,Nat.factorization_mul nz (prod_ne_zero_iff.mpr pp),
      Nat.factorization_prod pp] at h
    have ep : (∑ p ∈ X, p.factorization c) = if c ∈ X then 1 else 0 := by
      calc
        _ = ∑ p ∈ X, if p = c then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(prime p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have value : Nat.factorization (2^a*150345) c = if c = 3 then 2 else if c ∈ [5,13] then 1 else 0 := by
      rw [show (150345:ℕ) = 3*3*5*13*257 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by decide : Nat.Prime 3).factorization,(by decide : Nat.Prime 5).factorization,
        (by decide : Nat.Prime 13).factorization,(by norm_num : Nat.Prime 257).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega,Ne.symm sev]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [5,13] := by simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*131072*(∏ p ∈ X, A p) = 2^a*150345 := by
    have h : ((2:ℚ)^a + 1)*131072*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*150345*(∏ p ∈ X,(p:ℚ)) := by
      have z := congrArg (Nat.cast : ℕ → ℚ) balance
      push_cast at z
      exact z
    have pp : (∏ p ∈ X, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
      exact_mod_cast (prime p hp).1.ne_zero)
    apply mul_right_cancel₀ pp
    rw [mul_assoc,← prod_mul_distrib]
    refine Eq.trans ?_ h
    congr 1
    apply prod_congr rfl
    intro p hp
    have pos := (prime p hp).1.pos
    unfold A
    field_simp
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 2 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [5,13] then 1 else 0 := by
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
    · have := (prime p mem).2.1
      omega
    · simp at mem
      omega
  · decide
  · have hp : 0 < ∏ p ∈ X, A p := prod_pos (fun p _ => by unfold A; positivity)
    have eq : (2:ℚ)^a * (131072 * ∏ p ∈ X, A p) < 2^a*150345 := by
      rw [← cross]
      linarith
    have le := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp eq
    norm_num
    linarith
  · have big : (M:ℚ) ≤ (2:ℚ)^a := by
      calc
        _ ≤ (2:ℚ)^150 := by norm_num [M]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : 0 ≤ ∏ p ∈ X, A p := prod_nonneg (fun p _ => by unfold A; positivity)
    have mp : (0:ℚ) < M := by norm_num [M]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp
    have aux := mul_nonneg (sub_nonneg.mpr big) hp
    norm_num [M] at aux
    unfold M
    push_cast
    linarith only [aux,cross]

end FiveGap257

open FiveGap257

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H2 := by
  intro a P ha _ _ _ prime incl ban _ _ eq r hr out low five thir
  let X := P \ baseSet
  have split (f : ℕ → ℕ) : (∏ p ∈ P, f p) = (∏ p ∈ baseSet, f p) * (∏ p ∈ X, f p) := by
    rw [mul_comm]
    exact (prod_sdiff (show baseSet ⊆ P from incl)).symm
  have balance : (2^a + 1)*131072*(∏ p ∈ X, (p+1)) = 2^a*150345*(∏ p ∈ X, p) := by
    rw [split (fun p => p+1),split (fun p => p),pow_succ] at eq
    norm_num [baseSet,prod_insert] at eq
    linarith only [eq]
  have px : ∀ p ∈ X, p.Prime ∧ 17 ≤ p ∧ p ∉ baseSet := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pp,n2,n3⟩ := prime p mem
    refine ⟨pp,?_,miss⟩
    by_contra! h
    simp [baseSet] at miss
    interval_cases p <;> norm_num at pp <;> omega
  have st := residual ha px (fun p hp => (ban p (mem_sdiff.mp hp).1).1) balance
  apply block217 X st _ (fun p hp => (px p hp).2.2)
  intro q hq minq
  have qr := minq r (mem_sdiff.mpr ⟨hr,out⟩)
  have rq := low q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2
  have hqr := le_antisymm qr rq
  change skip true (q+1) = false
  rw [hqr]
  have h5 := Nat.mod_eq_zero_of_dvd five
  have h13 : (r+1)%13 ≠ 0 := fun e => thir (Nat.dvd_of_mod_eq_zero e)
  simp [skip,h5,h13]
