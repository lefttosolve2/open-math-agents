import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1

/-
# The branch with 47, 61, 191, 9343, 6143, 16381 and 28031 absent

We use the split of @PastaPastaPasta. Only 5, 7 and 11 can occur
as factors greater than three outside the given set. Since a is odd,
3 divides 2^a + 1, leaving at most two factors of three available.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace SevenExclusions

private def M : ℕ := 10^30
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  forceNat (Nat.gcd p m) fun d => d == 1 || d == p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p &&
  cond (Nat.ble 28032 p) true (!([2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031].contains p)) &&
  screen 96860034674100807654270511592668010667201626314798007481451041128698996596668575723514778212697040107873852231699171928585910657464791102662703745084507195094730264728009893589938915568035658552361164691176155262056532658534038388359741183093865975980169819433526353664847722290745814134834839854305952921418993502608283627496231490738665831307878296431258184426552537978694142492533802682566734177829169389626284601024916114432462124137254148660071471925701869809909047260450336745390675449948905197727873054843756933967795158350344865301923214035773228486924078768208109446643243333335461048644296704666643191803299313754650713192149587684263791859969155722534747060417191966138100058020986558761504049660507182181662309816049709215466689614313171245050177389285307189090224929654395623566731572045676070195262049465311681140075400486916667592344706373999582482736813829742391253867486532551783725142794020431376585113654913940589628857201504347564733293563175111689082534368648289800262217628952928029428241215958142296470426872845619954652163705329861419634339001570271052906172076971442426438239232136193489853065742908415876026472044637050007431856541746992806587510608416178263930059131619271718089461305333042360440435850861900280311409419048068257439497888317632892235173559414141037281521222831363209033186463794934212058465972507385001380045612238717319379082672553216431639296937001118663439554829146809653707264016853156682287069092172607223484594265229397619383453534964124868726989171511484675986767508245246273392294077326301282713696717840336120383696329074006839433055523593197908660016042639704517996889594214941324670601150213307178481457742855078943265099486346507281950359586490490738505363882767143460458366112762763421091170845172679862060093621681190928863634113470472351249726795066957970833902244639425935090476441525259456041872840279158685651139294189123317459602613158883256887175270903338078031293697063943582460417472394620150987865362581256724203770576760817156873253774844311673324390216833350022197474471585368754991440253690090816384884330825204710061486371083325333172854740839906506162913163105365634589441685704898242447982366029640142173462685035732142593053549810243081862989011201441731242211791022809121825667102324546851707891141488413574355126500485674535901813841386466241583739318019725369656217783648944808784595911157332545303696256991505336705549048502188153948823441927874055875984700580565816928931986057719363139194044727023802254641121460148259604663764088694157773279602620752993796647175317958409737506799637895780245315673055028337031296636406021126473175110841468369206685528577024374888322636143482463928175847331045301417614827979929900551237768005387414754994766682790934901110263469807597511385891961280085227734761719239919802490091285016785314937251464997552975213329233483053287682193052181521920661408007302851721211512005366853758583999612635074113501796098216265873400119596715004994739862485827286114839996931428190164329121921196870345635333697343011073554251912247047507591881843151685252988972903329664210026652473222724364170585207259056533449975565915351424707841204381719645854452550679313096798217310444128009286808148308438647998376224644620293406553029582907657557105262909196511597607805474246549056100661927250988195512740983077250061620638615059249514469508050636282458724466333491621368551752784569326942845324648784842329270335124861408324785593745795475700557373922117468452420440729891694578419749267705544343903322608268699740097421466834644072901072813194521907482671073565080464513326476353055459512671720566028195175012011412898989605533239543467796912214367515432778498050960111027543345393692348634384965206016307148815558374734432052234082198612223553678423286681103012959527127561591572804281481437832963913688993045819584877650824059502305856511206148227556043276711339364685316440980246555072492416120666929012725092611195842368032607588513999784008708047591876220134014418231758521950028240856465876752543366913257478011412856357737290420095699297561751957621387774801420775658008968836633567632526561157694212326066553468568160596174304519628506850808377413571060151960886132077506896526518125041574732924158522211303134592423613443154728458868040756616138624356845185548415917630173868658262339310100897148878153347711575115387454534897256910734378918616711912564851739479966412124799537528894472797408429892379463018620030941224382962974047717227383490674107525067539056448646789736290940347298851407246398444659792814484423445810417662357252444482225185722591960906841287444209758320569194039646071644183613585445160506512355824143427206196867219108983574666507758720946599964017180818727270823157270057357823347289547511505250755695647469396174865881460063897699987759232195220355489807027753837883052695686886420256026064990297699211981451654402629473335501164790375422293307212533684676687048231457881125784034526031516499717521455626475830077456884034015682679310327378571856457599340981911406477291930197515209838073306101399837601396351065759570560036737621317877834409820929886067387769411362166530091786385639871107296206676398581274671145867625318026319213749442634892024117399089501795287312318190179662787041020530622342251188349193089396519590657925154823718313553102884338387996980775548459900800513104720217433053533732355570343762081506812359970030590352888206909506992430337752281851453438778199862138762793860197532500402419965615547286991546429447201737088799095577940670132465037342087551176721574527047259187584586089042627585784997241223531237342447273913710287234568250944683956794820226958039184054659711447401931074547603398001580724061628552906273039588074773968478623841027453775776374568499552442920449005331051599908681762517269506737297224846643739297067639484339761328032426225566887077470753000559379628938696230745904052609966585052183139484759214113201546504246015785660626512277613372681526695534031966177964590064294672749238721387894153315720642222699564627404152254353276821094391352843182805411106070308855438097172427679086887462327897919725567511914431489341292148852486409961716949011701022300993509784074650132613469973707931549363345549066541172112378850523826641675476762200968140220609311432026817057355313020582460822203363739898798620231277009074023774391478601479945897244986353925195969357816437332016981456396638725554911438965658973617016743478193216636460791479720138763149608558306433862546356586814733333292185026560018650059253160195387597304403684895604327316495337648309173275750407234012348605688040800578644178464234177700916852521729019131935082346473821268708194486493961326161040937947586762582881502861584404209900717241996082340990295259628934808462573828079299933069044701472276923429949952840278423845196327768700431962428266635729386284306641317219292545947196531154370284443752877623661282771995638279250830494443940051729227122750883985026599524353025599713396206029183939945747033460825632545910344108418332816558330201448402297727253046141336656478494234808732703443697752647862080268185498848560758195672119257510862793331577898589146405810635402697540813181150718093146015753566722144234504055105805556042356854258343455833322117192697839390932803228286424656292887304489367385437942352489187871624353069798215850134974380229796434179988763807606621889192785586561521229344831114569189694436610822220949899827600304717048942999385556979477611184082979349001554691843234416553058339592224752460017723625694004506401358009896403708748717838930491853627950157133073053337335607645101230515020329897684324336817970610093616650821955458226591020659416022783222514068927076730185963213808318087139548984622052555635672326521805701253248302182714007099651727576849352419764290049182955848131459488822320858604396626114743805469293005650434354555248621436769255409732754232725265121947608914720042874934727216247394142708835449938170047417370158543888464491744063395367196976036007139463106769679731423506674606943859334565856649106618800673731395052166835678344997124803908897183499442554169965630792602641474217779373529223859487697976045344334703311170492451543597981555452874802105968773867239986007702236904446715645039217540120685451739711794986342224311099543100137135795714668809694958409995481326287418289391085293524930446796657289236313992482506902885241909437938536970579385029120052657292087314514600390525708457084900097524035579008553138706763511260312593235813203751348486790746525095964025860998879720932826923442291803280823151691288875316913259636125364237869293536940166707989763673490589030697285022146519315947698186363944696953342035502308136832383173613338664693365353829028442233879925056742010478358298207009936549713696338456023287648442627734703427914653227030817419192101406101228553634982307050419066778331755286955671027014125230743950100865741377661837431645974884132403243554630864611356105395476476455836434280885657908241079647423215905533661469494705956668099399413473257625934517501725444465332025754189811019816905814169026521570508965240142087776238056522381295811122490497368740742437348723419029746542101903559825670824962231103382513110554078068088713460635377563908456752874648554781349756866684663679318968585920937090336401720180808068069240390554228083346814519630931021764326527008534897312414855295277736854022350462839596330241177906429520980086263031934051410102659469416420804663881043139974656149539075570238398375643598758472688673617167331 p &&
  screen 4926616559870805921022877203122886125340475544061604427704688573725544080891401519742049474518057081433629909885309706170600297371125772043165674589894436591570953462068318632919689677484209774477077547638433690355599443826460223144392588068357415032835673546707296426559566831370575607135565160631025577936386588937955023230202019286352647419414523689029244274572627283745740179594931926818401865941171361095981950279732450528755928722541954215106048328471512420302543760834975606540250201007634195 p &&
  screen 393067471348397749512245 p &&
  screen 90548773879 p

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
      (emit lo u (3*v) (cond (j == 1) l
        (emit lo u (9*v) (cond (j == 2) l (emit lo u (27*v) l))))))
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
  if n % 27 = 0 then j-3 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))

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

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031] : List ℕ).contains p = false := by simpa using out
  simp only [keep,forceNat_eq,screen_ok _ hp,no]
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
      · apply emit_old
        cases (j == 2) <;> simp only [cond_true,cond_false]
        · exact emit_old mem _ _ _
        · exact mem
      · exact mem
    · exact mem
  | cons h H ih =>
    rw [walk]
    apply ih
    cases Nat.ble (h*v) u <;> simp only [cond_false,cond_true]
    · exact mem
    · exact ih mem _

private lemma walk_new {j lo u x : ℕ} {H : List ℕ} (cap : j ≤ 3)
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
      · rw [show (j == 1) = false by simp; omega,cond_false]
        apply emit_old
        by_cases two : k = 2
        · apply emit_new _ (i := i) _ lt le small allowed res
          rw [two,show (3:ℕ)^2 = 9 by decide,mul_comm b] at rep
          exact rep
        · have three : k = 3 := by omega
          rw [show (j == 2) = false by simp; omega,cond_false]
          apply emit_old
          apply emit_new _ (i := i) _ lt le small allowed res
          rw [three,show (3:ℕ)^3 = 27 by decide,mul_comm b] at rep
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
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ))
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
  cap : j ≤ 3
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
    split_ifs with full nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero full
      have ge := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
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
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ))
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ)) :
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ))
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

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.1 e.2.1 e.2.2.1 X →
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (tail j u H+1) (a*M/b)) &&
      (discard j u (a*M/b-tail j u H) (decreasing l)).all (fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))))) = true at pass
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
    have next := s.remove hp first
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,47,61,191,9343,6143,16381,28031} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 44 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 44 s out pass
private def e0 : Entry := (992,275738559378159626595,114521084813128950671715,0,[991,383,257,127,73,13])
private def e1 : Entry := (131072,491949531902466307158845118289274077625295,145781306513317877085300486838437862901091318735,0,[131071,12241,8221,103,73,31])
private def e2 : Entry := (253952,1995869332115514281378810885919971172588495,282452324086667441338580951797942593873511619535,0,[253951,12241,8221,103,73])
private def e3 : Entry := (12242,12238930665796288852701544332932105265,1112231588324784865342451700516802823668785,0,[12241,8221,103,73,31])
private def e4 : Entry := (131072,425452045689271207669290989543385637879845,145249322667630060966512138145437846371832987685,0,[131071,12241,8191,4111,103,73,31])
private def e5 : Entry := (12242,11700629336588138988444539185061527515,1108172842716009345824111650520998896566235,0,[12241,8191,4111,103,73,31])
private def e6 : Entry := (8192,8350778474211673088625773867805675,90529600744711162962512184504615545835,0,[8191,6121,4111,103,73,31])
private def e7 : Entry := (262112,20669086773906934004782721851742334282636753009147675,6266032440832258524635811978007259337875111362067929267995,0,[262111,131071,126943,16447,6121,103,73])
private def e8 : Entry := (8192,7287164520692493588936059674153755,87358532268126777784550191177282867995,0,[8191,6121,3967,257,103,73])
private def e9 : Entry := (4112,681833315130214256810445645,1805640551261742284323326577485,0,[4111,3061,103,73,31])
private def e10 : Entry := (3062,272630119116812271129315,439221734678117802073297635,0,[3061,257,103,73,31])
private def e11 : Entry := (131072,4675990797880855685388276615495,341683396549351815077861660435171655,0,[131071,8221,823,383,73,31])
private def e12 : Entry := (131072,4507279081477744521552805447245,340436528541021860759368064788285005,0,[131071,8191,4111,823,383,73,31])
private def e13 : Entry := (1048574,113102594295063449385717555791863239726165364905,189349916697305727029794092578590514535848277945061545,0,[1048573,1048447,131071,3967,823,383,257,73])
private def e14 : Entry := (1048448,280076812225615971243890932374924988523805,180578669007599592045374134732241355190194939165,0,[1048447,524287,131071,3967,823,383,257,73])
private def e15 : Entry := (131072,1449436190946038454043650610845,328511726762888280620874024085411485,0,[131071,8191,3967,823,383,257,73])
private def e16 : Entry := (3968,41036430582747189114525,305990073698127365607945885,0,[3967,823,383,257,73])
private def e17 : Entry := (824,29780822444179441635,77133872875756835293155,0,[823,383,257,73,31])
private def e18 : Entry := (131072,1633194567789756984391442469034455071245,283295616953670052089318964675191992618711565,2,[131071,63487,52321,25111,8191])
private def e19 : Entry := (1048448,152850768581788997889178262575103195846657225,234956187921727958019314958372006965039666759845065,2,[1048447,131071,52321,50221,31])
private def e20 : Entry := (253952,2299487149214168548446649934310083084215,434193902647233254050582960104945674978541495,2,[253951,52321,50221,8191])
private def e21 : Entry := (52322,15787399970640344673617956544684105,1709754648129888262107977366125534748745,2,[52321,50221,8191,31])
private def e22 : Entry := (52322,992234792154330367426702643725,34044615760934435039285903628472845,2,[52321,25111,8191,31])
private def e23 : Entry := (33024,25525530766392292475304465,606462190964649658841728711185,1,[33023,18541,8191,103,31])
private def e24 : Entry := (26574,16953192255027921825647715,488008957408582968973177998435,1,[26573,18541,8191,31])
private def e25 : Entry := (66048,1070982230012148342544159228725,54752783870012901245412540898362165,1,[66047,63487,13183,8191,127,73])
private def e26 : Entry := (131072,34793797747536563086436171335484235,5298900473894781331015744248957066167115,1,[131071,63487,48767,13183,8191,73,43])
private def e27 : Entry := (100448,1278701758653025025310582515925,63963366678401188914508165896087765,1,[100447,48767,13183,8191,31])
private def e28 : Entry := (66048,622712379704931245493078239925,42057886039487125790083534928259765,0,[66047,48767,13183,8191,73,31])
private def e29 : Entry := (786432,2496634526438354202721008728126376610984647513994965,1551159046278726731042710138951288118516952905968698128085,0,[786431,524287,262111,253951,131071,33023,13183,127,73])
private def e30 : Entry := (33554168,1151917500611474386656706494892764942816571277779796858034494582039401123003272266625,33474734585344443408105898928614640023832777874065304800983858159226314458058438228652065665,1,[33554167,13393927,8126431,2113471,524287,524221,73])
private def e31 : Entry := (16252862,93634747824531183965696218072124268862721729265297930191656431357483667767165,1210577434003920850736821580554773022087780474809669472299996224937518820320066748285,1,[16252861,4194271,2113471,524287,524221,13183,127,73])
private def e32 : Entry := (16777184,99058305635628804379073040058084053638003290722519138997071475428153381834015,1249631012407858704404556249839131000691492721786565141133642105539813378977023085855,1,[16777183,8126431,4194271,2113471,524221,13183,127,73])
private def e33 : Entry := (8126432,10343944772673319855693299129084388553754298803447516612720893021215425,74483959101349654730746886997604484655826471093899681557603687433093707029185,1,[8126431,4194271,2113471,524287,524221,13183,127,73])
private def e34 : Entry := (8126432,4676986056167968603257622573818064338307292255605276828430792379162975,59463997880834689323237832491182773450934972431436189888942882541364887773535,1,[8126431,3348481,2113471,524287,524221,131071,73])
private def e35 : Entry := (2113472,1093403909599949401648433602215544592224488009251829167745,2185276588868741896313991706647022977778463311550438304727021185,1,[2113471,524287,524221,253951,131071,13183,127,73])
private def e36 : Entry := (2113472,929587469697173086184713825985283091754477308443348138945,2117244758914699864903872034500200521224177006262204614865025985,1,[2113471,524287,507901,262111,131071,13183,127,73])
private def e37 : Entry := (524288,5682675372579456231727767645420531700930840875,1972403232170052720509123036796982975641795537013035,1,[524287,262111,253951,131071,33023,13183,127,73])
private def e38 : Entry := (262112,18014417946603405575585499045270628726485,3762067783809350070684802478026315692820526805,1,[262111,253951,131071,33023,13183,127,73])
private def e39 : Entry := (1048448,948278390259888288289106824937168175662034397251765,1539039087378495237790166742846708679369921162095259633845,0,[1048447,524287,253951,195071,131071,33023,13183,73])
private def e40 : Entry := (2113472,2319704596956603377137429021325067586641492891570165,4754819671922882984356620105388555753082834396605388066805,1,[2113471,1048447,253951,149503,131071,13183,127])
private def e41 : Entry := (253952,4108815369016770259156869592163788982325,2145810057124078209680593431303410673431283765,1,[253951,149503,131071,33023,13183,8191,127])
private def e42 : Entry := (524288,17477558761822856309310996035453890619445,4430068467615451769509902651762628506055370805,1,[524287,149503,131071,33023,13183,8191,127,31])
private def e43 : Entry := (196584,82823413298571998145513561237891795,11110597121562368476781018534429168904915,0,[196583,131071,33023,13183,127,73,31])
private def e44 : Entry := (149504,49452323748246944728612269336270795,8449701151498037848563673430320851949515,1,[149503,131071,33023,13183,8191,127,31])
private def e45 : Entry := (195072,81751682470192824807230749994152395,11025140989303717926444046873481595089355,0,[195071,131071,33023,13183,8191,73,31])
private def e46 : Entry := (63488,120992471085737886161381619765,27375977436362530286421159751186485,1,[63487,33023,13183,8191,127,73])
private def e47 : Entry := (131072,708816685435961202567996854325,56518605991170998900113532372734005,1,[131071,33023,13183,8191,127,73,31])
private def e48 : Entry := (149504,869132380258749379769801009205,64466595597027853976575088542246965,1,[149503,33023,13183,8191,127,31])
private def e49 : Entry := (507902,199755747394639123226631782870885705,42292300317758675065938712471727719392585,2,[507901,25111,13183,8191,127])
private def e50 : Entry := (262112,62791135377796101021300898088901155,21825665097308420499680571341023199910435,2,[262111,253951,25111,13183,127])
private def e51 : Entry := (16777184,31590456544825626547938834826901152948334824355,396345140190139255464857045454405715936290562095909795,2,[16777183,1048447,131071,25111,13183,127,31])
private def e52 : Entry := (13393928,20455999367839856955556159294935685639722264875,316418905039749003603921250203445476373084351497005355,2,[13393927,1048447,524287,131071,25111,31])
private def e53 : Entry := (1048448,3291047788575789001004557601306394582205,23624057756903483467090812888814869333921586365,2,[1048447,524287,131071,25111,13183,127,31])
private def e54 : Entry := (1048574,3294151192936985237648155741905423350455,23626896842977810389593193497871875242218404535,2,[1048573,131071,25111,13183,8191,127,31])
private def e55 : Entry := (786432,58433929977967632488299257256853955,33798665230627136374108267571463319568835,1,[786431,131071,25111,13183,8191,127,31])
private def e56 : Entry := (131072,128951021709977560192518864445,42977279927453440129023738346356285,2,[131071,25111,13183,8191,127,31])
private def e57 : Entry := (253952,557242410256084552688599555645,83268787259246733253013308640321085,2,[253951,25111,13183,8191,127])
private def e58 : Entry := (24768,3258825162154657768587915,323401260540739640346422329995,0,[24767,13183,8191,127,73,31])
private def e59 : Entry := (31992,8017825854141926353646115,417730436708475060940864729635,1,[31991,13183,8191,127,73])
private def e60 : Entry := (66048,30453114830653335397491915,862425124356370615171807470795,1,[66047,13183,8191,127,73,31])
private def e61 : Entry := (25112,3485444242725480082162115,327893126072536565136633872835,2,[25111,13183,8191,127,31])
private def e62 : Entry := (33024,8697683095854393294368715,431206033303865835311499358155,1,[33023,13183,8191,127,73,31])
private def e63 : Entry := (63488,28766647254312332133683915,828997287840672570221395989195,2,[63487,13183,8191,127,73,43])
private def e64 : Entry := (48768,19069458690351563366787915,636787227875408811756529969995,1,[48767,13183,8191,73,43,31])
private def e65 : Entry := (26162,1255838640412556026992165,308435832571738416712090408485,1,[26161,11903,8191,73,43])
private def e66 : Entry := (48768,12528378630710811916362315,574958535492755145743607390795,0,[48767,11903,8191,103,73,43])
private def e67 : Entry := (33024,4677592573590766763648715,389338194221035806547278833355,0,[33023,11903,8191,127,103,73])
private def e68 : Entry := (262112,25558466226829385422614019647221105237685,6037850241509603231170963251685712779976974005,1,[262111,195071,131071,85303,103,73])
private def e69 : Entry := (210944,6499015083364656702030987752492330950165,3724083456504628632235298119576262708528193045,2,[210943,149503,131071,85303,8191,127])
private def e70 : Entry := (196584,187746068762930386620075565678071795,23214019112346508077507454835293107785715,1,[196583,131071,85303,127,103,73])
private def e71 : Entry := (240608,256235988737528279555654078934629195,28412708609413612921793014581908755004235,2,[240607,131071,85303,8191,127])
private def e72 : Entry := (195072,185393789119972181683709158444655595,23035470626984763062866355291024462078955,1,[195071,131071,85303,8191,103,73])
private def e73 : Entry := (149504,114501805806268820215227382775138795,17654453840632913309449937279626547022315,2,[149503,131071,85303,8191,127,103])
private def e74 : Entry := (131072,1555740504601987391776724360725,118087622593746702804960016050691605,2,[131071,85303,8191,127,103,73])
private def e75 : Entry := (131072,1171929184105488829304323924885,102671707969361121026639971752829845,2,[131071,74167,10663,8191,103])
private def e76 : Entry := (262112,126555851608917142567875260536720725,23213957922129354064263402634987966434645,1,[262111,131071,63977,127,103,73])
private def e77 : Entry := (255908,121464089063850901747782844980123585,22664498361298673502918437524986992252865,1,[255907,131071,8191,127,103,73])
private def e78 : Entry := (131072,820722524994558481639654345035,88565370862456570171657819149093195,1,[131071,63977,8191,127,103,73])
private def e79 : Entry := (131072,296497472484524076538611723885,67509690058136823507842456921140845,1,[131071,48767,10663,8191,103,73])
private def e80 : Entry := (48768,6191707322933833948762515,515061989747059406793588642195,1,[48767,10663,8191,103,73])
private def e81 : Entry := (63978,11416838350930174232835765,675705311338561315406595045045,1,[63977,8191,127,103,73])
private def e82 : Entry := (85304,18743014833707948913844715,900943935681780888258730123755,2,[85303,8191,127,103,73])
private def e83 : Entry := (79104,16613112639521406523229715,835461450877881359435545396755,1,[79103,10663,8191,127,73])
private def e84 : Entry := (74168,14917435666859346323217515,783328943621099411972442201195,2,[74167,10663,8191,103])
private def e85 : Entry := (10124288,7419849584825510321770090124130915308766097049754841176038993535,577753175859344304867842303086021542229217389872261657728621235027865215,1,[10124287,8126431,1048573,262111,149503,131071,127,43])
private def e86 : Entry := (524288,7958336844948304945195560756739572861149377995,6696985684528084496996157547148740066225740509869515,1,[524287,262111,253951,149503,131071,9887,127,43])
private def e87 : Entry := (507902,122321887117823189140165669410089629157055,24751646957558675247279451726658810722903688895,1,[507901,149503,131071,9887,8191,127,43])
private def e88 : Entry := (262112,353775428197442518559902550641776075,50299116179451893755644124586169802331595,1,[262111,149503,131071,9887,127,43,31])
private def e89 : Entry := (253952,4433030055200331223849611886485,325968119059646354025408016244866965,1,[253951,131071,9887,8191,127,73,43])
private def e90 : Entry := (149504,2081840917208156041041445025685,191900058293821677669552687930570645,1,[149503,131071,9887,8191,127,43,31])
private def e91 : Entry := (8126432,56165268970708534113571977690547552315857558070025326872705,306692947676952482199917512879129479991877255398564886586323552385,1,[8126431,2096893,524287,131071,100447,9887,127])
private def e92 : Entry := (253952,119320883925116516747837798528778315,32742519655184297322790159007748152033355,1,[253951,131071,100447,9887,8191,127])
private def e93 : Entry := (2147477504,363265993074157199128209353952115104926515059993461584885545,494237009880519920259328614931741219499370101588299640266161488721705,1,[2147477503,4194271,1048447,74167,9887,43,31])
private def e94 : Entry := (1048574,13148467746122135108884142093070558228414291465,54871919535269749302929738082337045367937382063627785,1,[1048573,1048447,131071,74167,9887,43,31])
private def e95 : Entry := (524288,107165392292938564803721458291411075,49912003248886933841151128925762593327235,1,[524287,131071,74167,9887,8191,43,31])
private def e96 : Entry := (131072,385980920848450641492999305085,95199772736853925123360161372993405,1,[131071,74167,9887,8191,43,31])
private def e97 : Entry := (131072,145567509449894125787660552085,81491067074907238317671829318797205,1,[131071,63487,9887,8191,127,73,43])
private def e98 : Entry := (149504,27053324452517236260702315,1464092425432183150121328805995,1,[149503,9887,8191,127,43,31])
private def e99 : Entry := (131064,22508647384475455672984515,1283508327956082621782517523395,0,[131063,9887,8191,73,31])
private def e100 : Entry := (63488,5854032549877225467148395,621732244927613570642413877355,1,[63487,9887,8191,127,73,43])
private def e101 : Entry := (131072,22510619044808662519226475,1283586672466918240232989892715,1,[131071,9887,8191,127,73,43,31])
private def e102 : Entry := (74168,8486199094708365200164995,726322166893164202023026919555,1,[74167,9887,8191,43,31])
private def e103 : Entry := (100448,14963103289292855105003595,983683884988170811824760135755,1,[100447,9887,8191,127,31])
private def e104 : Entry := (13578,708064512606139884195,13448005254566497699799715,1,[13577,8191,127,103,43])
private def e105 : Entry := (19158,1406104322343398773095,18974989810836738339475815,1,[19157,8191,127,73,43])
private def e106 : Entry := (26162,2282281889977764589915,25912444977882753651355995,2,[26161,8191,73,43,31])
private def e107 : Entry := (18288,1297270158459632602245,18113255659590302970924165,0,[18287,8191,103,73,43,31])
private def e108 : Entry := (9888,246457541650855780245,9793063854452306309046165,1,[9887,8191,127,73,43,31])
private def e109 : Entry := (13184,658776397008204399925,13057748638944548808754485,2,[13183,8191,127,73,43,31])
private def e110 : Entry := (18542,1329044730444088472815,18364842411793285250938095,2,[18541,8191,103,43,31])
private def e111 : Entry := (10664,343532611965571353325,10561691097403149810191085,2,[10663,8191,127,103,73])
private def e112 : Entry := (25112,2150930312876667487165,24872421002240504068621245,2,[25111,8191,127,103,31])
private def e113 : Entry := (11904,498652569684962217525,11789909887685425507896885,1,[11903,8191,127,103,73,43])
private def e114 : Entry := (210944,9413851905085079871193775,2009934486336085193990198428335,2,[210943,12553,127,31])
private def e115 : Entry := (12554,89797205743229089105,9528329863214637100971345,2,[12553,127,103,31])
private def e116 : Entry := (13184,132394982996592571255,10006530119235127929746295,2,[13183,6277,127,31])
private def e117 : Entry := (52322,8510178986560801484849915,910850321130995355453627319035,2,[52321,5503,73,31])
private def e118 : Entry := (524288,2721655867310848521601314701935,847862632181200084322054854921142895,2,[524287,131071,18541,5503,103,31])
private def e119 : Entry := (131072,8275658767941739096587665,1617172716815789985870439005585,2,[131071,18541,5503,103,31])
private def e120 : Entry := (19158,184603214766901185255,12748061156029126001969895,1,[19157,5503,127,73])
private def e121 : Entry := (18288,146000651382130950405,12169118043550901873885445,0,[18287,5503,103,73,31])
private def e122 : Entry := (26162,495376035395557190875,17408885937405541856111835,2,[26161,5503,73,31])
private def e123 : Entry := (18542,157270825059983409775,12338142814320406389441135,2,[18541,5503,103,31])
private def e124 : Entry := (63488,1151541680656007245605,37948318954709445888651045,1,[63487,4943,127,73,43])
private def e125 : Entry := (4464,13137497374156155,539689555120470189435,0,[4463,127,103,73,43])
private def e126 : Entry := (7874,115546568640908405,952044783209379744885,2,[7873,103,73,43])
private def e127 : Entry := (8192,125096740096282955,990499024421190078795,2,[8191,127,103,73,43,31])
private def e128 : Entry := (5504,44370762511230155,665451853423246124235,2,[5503,127,103,73,31])
private def e129 : Entry := (4944,27552850514344155,597733692798674467035,1,[4943,127,73,43,31])
private def e130 : Entry := (4128,3046750176024555,499058658745727195115,1,[4127,127,103,73,31])
private def e131 : Entry := (258,1027578452976075,244707076497678795,1,[257,103,73,31])
private def e132 : Entry := (104,7673434363595,952167612831435,2,[103,73,43,31])
private def e133 : Entry := (32,6194195,79594515,2,[31,19,13,11])
private def e134 : Entry := (4,2203,10395,2,[5,7,11])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 [e1,e2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, b2, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b5 : excluded e5 := by
  apply exclude e5 [e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b6 : excluded e6 := by
  apply exclude e6 [e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b7 : excluded e7 := by
  apply exclude e7 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 [e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b7, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 [e3,e6]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, b6, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 [e8,e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b13, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 [e14]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 [e15]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b15, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 [e11,e12,e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b11, b12, b16, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 [e19,e20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b19, b20, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 [e18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b18, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b28 : excluded e28 := by
  apply exclude e28 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b29 : excluded e29 := by
  apply exclude e29 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 [e30,e31,e32]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b30, b31, b32, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 [e34,e33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b34, b33, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 [e29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b29, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 [e36,e35,e37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b36, b35, b37, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 [e40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b40, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 [e41,e42]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b41, b42, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 [e39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b39, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 [e38,e43,e44,e45]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b38, b43, b44, b45, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 [e51,e52]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b51, b52, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b54 : excluded e54 := by
  apply exclude e54 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 [e53,e54,e55]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b53, b54, b55, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 [e49,e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b49, b50, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b59 : excluded e59 := by
  apply exclude e59 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 [e56,e57]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b56, b57, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 [e46,e47,e48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b46, b47, b48, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 [e25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b25, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 [e26,e27,e28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, b27, b28, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b68 : excluded e68 := by
  apply exclude e68 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b69 : excluded e69 := by
  apply exclude e69 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b70 : excluded e70 := by
  apply exclude e70 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 [e68]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b68, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 [e69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b69, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 [e70,e71,e72,e73]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b70, b71, b72, b73, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 [e76,e77]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b76, b77, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 [e79]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b79, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b81 : excluded e81 := by
  apply exclude e81 [e78]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b78, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 [e74]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b74, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b83 : excluded e83 := by
  apply exclude e83 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b84 : excluded e84 := by
  apply exclude e84 [e75]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b75, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b85 : excluded e85 := by
  apply exclude e85 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b86 : excluded e86 := by
  apply exclude e86 [e85]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b85, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b87 : excluded e87 := by
  apply exclude e87 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b88 : excluded e88 := by
  apply exclude e88 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b89 : excluded e89 := by
  apply exclude e89 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b90 : excluded e90 := by
  apply exclude e90 [e86,e87,e88]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b86, b87, b88, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b91 : excluded e91 := by
  apply exclude e91 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b92 : excluded e92 := by
  apply exclude e92 [e91]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b91, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b93 : excluded e93 := by
  apply exclude e93 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b94 : excluded e94 := by
  apply exclude e94 [e93]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b93, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b95 : excluded e95 := by
  apply exclude e95 [e94]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b94, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b96 : excluded e96 := by
  apply exclude e96 [e95]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b95, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b97 : excluded e97 := by
  apply exclude e97 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b98 : excluded e98 := by
  apply exclude e98 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b99 : excluded e99 := by
  apply exclude e99 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b100 : excluded e100 := by
  apply exclude e100 [e97]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b97, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b101 : excluded e101 := by
  apply exclude e101 [e89,e90]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b89, b90, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b102 : excluded e102 := by
  apply exclude e102 [e96]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b96, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b103 : excluded e103 := by
  apply exclude e103 [e92]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b92, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b104 : excluded e104 := by
  apply exclude e104 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b105 : excluded e105 := by
  apply exclude e105 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b106 : excluded e106 := by
  apply exclude e106 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b107 : excluded e107 := by
  apply exclude e107 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b108 : excluded e108 := by
  apply exclude e108 [e98,e99,e100,e101,e102,e103]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b98, b99, b100, b101, b102, b103, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b109 : excluded e109 := by
  apply exclude e109 [e58,e59,e60,e61,e62,e63,e64]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b58, b59, b60, b61, b62, b63, b64, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b110 : excluded e110 := by
  apply exclude e110 [e23,e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, b24, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b111 : excluded e111 := by
  apply exclude e111 [e80,e81,e82,e83,e84]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b80, b81, b82, b83, b84, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b112 : excluded e112 := by
  apply exclude e112 [e21,e22]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b21, b22, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b113 : excluded e113 := by
  apply exclude e113 [e65,e66,e67]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b65, b66, b67, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b114 : excluded e114 := by
  apply exclude e114 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b115 : excluded e115 := by
  apply exclude e115 [e114]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b114, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b116 : excluded e116 := by
  apply exclude e116 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b117 : excluded e117 := by
  apply exclude e117 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b118 : excluded e118 := by
  apply exclude e118 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b119 : excluded e119 := by
  apply exclude e119 [e118]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b118, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b120 : excluded e120 := by
  apply exclude e120 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b121 : excluded e121 := by
  apply exclude e121 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b122 : excluded e122 := by
  apply exclude e122 [e117]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b117, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b123 : excluded e123 := by
  apply exclude e123 [e119]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b119, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b124 : excluded e124 := by
  apply exclude e124 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b125 : excluded e125 := by
  apply exclude e125 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b126 : excluded e126 := by
  apply exclude e126 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b127 : excluded e127 := by
  apply exclude e127 [e104,e105,e106,e107,e108,e109,e110,e111,e112,e113]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b128 : excluded e128 := by
  apply exclude e128 [e120,e121,e122,e123]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b120, b121, b122, b123, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b129 : excluded e129 := by
  apply exclude e129 [e124]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b124, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b130 : excluded e130 := by
  apply exclude e130 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b131 : excluded e131 := by
  apply exclude e131 [e10,e17]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, b17, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b132 : excluded e132 := by
  apply exclude e132 [e115,e116,e125,e126,e127,e128,e129,e130,e131]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b115, b116, b125, b126, b127, b128, b129, b130, b131, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b133 : excluded e133 := by
  apply exclude e133 [e0,e132]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, b132, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e134 := by
  apply exclude e134 [e133]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b133, by simp⟩

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ [5,7,11])
    (odd : Odd a)
    (balance : (2^a + 1)*8192*(∏ p ∈ X, (p+1)) = 2^a*10395*(∏ p ∈ X, p)) :
    State 2 [5,7,11] 4 2203 10395 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 2 else if c ∈ X ∨ c ∈ [5,7,11] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*3465 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*3465*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*3465*(∏ q ∈ X,q)) = 2^a*10395*(∏ q ∈ X,q) by ring, ← balance]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left d3 _) dvd_rfl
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
    have value : Nat.factorization (2^a*3465) c = if c = 3 then 2 else if c ∈ [5,7,11] then 1 else 0 := by
      rw [show (3465:ℕ) = 7*11*5*3*3 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 7).factorization,(by norm_num : Nat.Prime 11).factorization,
        (by norm_num : Nat.Prime 5).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [5,7,11] := by
        have ex := (prime c mem).2.2
        exact ex
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*8192*(∏ p ∈ X, A p) = 2^a*10395 := by
    have h : ((2:ℚ)^a + 1)*8192*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*10395*(∏ p ∈ X,(p:ℚ)) := by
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
      if c ∈ X ∨ c ∈ [5,7,11] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl <;> norm_num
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
        rcases h with rfl|rfl|rfl <;> norm_num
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
    have eq : (2:ℚ)^a * (8192 * ∏ p ∈ X, A p) < 2^a*10395 := by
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

end SevenExclusions

open SevenExclusions

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h61 h191 h9343 h6143 h16381 h28031
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have red : (2^(e+13)+1)*8192*(∏ p ∈ R, (p+1)) =
      2^(e+13)*10395*(∏ p ∈ R, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [pow_add] at balance ⊢
    norm_num at balance ⊢
    linarith only [balance]
  have px : ∀ p ∈ R, p.Prime ∧ 4 ≤ p ∧ p ∉ [5,7,11] := by
    intro p mem
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    exact ⟨pr,by omega,by simp; omega⟩
  apply block R (residual large px odd red)
  intro p mem
  have out := (prime p mem).2
  have absent₁ : p ≠ 47 := fun e => h47 (e ▸ mem)
  have absent₂ : p ≠ 61 := fun e => h61 (e ▸ mem)
  have absent₃ : p ≠ 191 := fun e => h191 (e ▸ mem)
  have absent₄ : p ≠ 9343 := fun e => h9343 (e ▸ mem)
  have absent₅ : p ≠ 6143 := fun e => h6143 (e ▸ mem)
  have absent₆ : p ≠ 16381 := fun e => h16381 (e ▸ mem)
  have absent₇ : p ≠ 28031 := fun e => h28031 (e ▸ mem)
  simp at out ⊢
  tauto
