import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-
# The branch with 1951 but without 191

We use the split of @PastaPastaPasta. Two further primes are forced by
successor divisibility. Removing the four specified primes leaves only
5, 7, 11, 47 and 1951 as possible factors greater than three outside the
remaining set. At most one more factor of three may occur in the shifts.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FourPrimes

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
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381].contains p)) &&
  screen 821500679335783574316155230610964761944086236128077015710631189078971207694831530572577438501987427828672745030279939309362524593342448080116636188348395917122273363442514247928667767829210492018445023229679967264895526286036308089473629172582737359216661266781377538818191752794589900828059570165442429622147490842442947465650958902846460940275305793655096153667806799018940969160920420233605189718721251388203208273477643284170740450281341509632064025486874502538570361501355946954977235114990985270167791170109795236688435243164922180798229502548086661818372122867431548405796543647166724442046026592508966790275290547574825719104890008193859502109045484519008443278745271742225851604678573849292090799605481268844003471064372096759958893489002387314207132143972318582357484185458616776574579053935889952587051918687182338252360186654705455916475148743199431366284537566745901605259879380633793178854020478519765400954632667983242209970012185334835297493699739824281532101268834825716514995603447740143509342686705891347152453554859008630143407707521487876772096931068677593325951949949633731103598730067102836522477608524517323309356828847430538452830104142557838955138227655650376304867688278761533036945597466434340871629132553093724395991831545767947315314289711418961211175469936401785196480343704868664733078803939158742756849843108212682281516326128364313561492570069938758821921502292981191185130561857347211960865211499047010567431091763066927878723690126000328623580333133700497013546095289552281914630881983975557717156515392402634038600177075941703366555248700341323051794379440473248040103291356849018846501865417441464500915331172898035603599696750516060462644968783245274157933833998015224479426615936636082376916573338232460300198057843311215177474092124148203937284969404978306075552312574114615479259772299474179236462520022404225936150914521296211654923905975701706393175224435276217723256944370408096603764466717859602559104235725349701339696581927049302555432398949056337678610376791725244726383321608295667230492809085600399737281842739216449015499472812678484987423331775916733482075827273164474159054591264122754428663286970511391786513853116538427631153358868110697963781031813073957319877366082690142835193246680445512923087437252649848371447053289389797560074396408689440667773175641322850719026952712619237705679469687444739279148551564994740410577447128549195611270041352532605524081655269939985130763390270057963415593413454155768315166190094892379814957257143464239319270942238480352768260991360069658396557510258378469832447791199103900959346516442516177962765712057353779507908993194553216574753453397427011090542874810494446282792856409294264520713705987792281016862639106914788824755942472276947621816904164516638159814019148404047687831920776578558439727589588398783948920484751317797715519745108497174933694575259056343857364328443525802561595479852083451817481706826516061131079449386627357644814571639285539829212602464588421473058074152023091713797818678639299220462778009883011069005400872458303208213269752235104205679721726309646661281694018123948713696644661776519577789865166230257072176758656882550042618080986905038004418121994727745006946238807098466180868318652900644663011445495265291070948769351340018131506584760185791749293821431361070996646681454559615294054675697001088902153594190320873109779746039817278174584089919481850254331191233021976495026725993865572308274973582954130545190080831464167846686190684196432866295916190863613776181193313089652456674718452170407231823608852130671293121132576065055030791748226673396054647353190440019306973648936802323591861397121843530945172331939968824800985491968492985943394993994410319325220314769522049957293096739387739791794177123496001638648877247652548685799891056671556163356134168529531631969638166842599832156583368782680340331024973638976515148675455477078101996892197099401051722039889173049665705257813206042399378555204058284078404825248126009174550879598017994345596617601410084175797391580303483581643081698479659789980367394334307338960000129811424724196755486012531456409948420193957021954461331284819364533692302671129011256597499880485490433131345928518027766177912272774285608882107672502976557390524027911373315525001292592969048980008832021353603799378061415383709134238331499392211878053218695183934951680756341767155747441110129261946471349701652941759770253958525543907922825110044175938769411967747879654497039061284263769709332767956079741364766681748716147103150858173068428383409863778715239840371614174876416886748685698228401555692980880315175023536909223051236969725125813428171510798199759469890252920240001713616633142869893823701891496941311839126890098307466878243003858122328707898575043086402717593165258662250763591544796456884265279337041790039938137548691038269741510974320589049776998079237531640563884323818826654521307908867836894781788140454787885132384590595194871796264675480772634629301756752582842718589835389883977370137356441807602493300020063663220590682249846282607938123604443025698359632821236771736140846303646801340218311755342194576530271770965554268268664564769553686512378815057200783008545139492489573498611899738618118384467512768106157651725365633464457151948089520766598782994605302287664201205834791908574487147931550670290992328976209018263495255740826353874231567337340457037921464996479623370654726350097538192755094169581319586266213523523252172520460408724630312610228591868448544914978074490765010313651644036401565033665328778085948793864830831314547606771555316459284384866029914626496215290684718694084581055442923886597793439922905867106913691679163660610903918255739136370985871812027126542135674736157491767458053035139605901231012279889276059820976986118936203739995327780780884153835919252238711907240403823302175715253418410765320942253497611772952730930963392839718044562375358065200733828293192570294344079081857715931306271457283953873391713736098014811531824255947231619222880458952424490868734027026634131469689721626685696490847540958670114327996496504283277262949472922261527181117539032519440420875023715075659983051947721492758426275710964749680011138858271034192430947935443400600366575462526882760886660340212166216176522526621221824888670853549709389189261488213965816672003489472411979461532596019937645661033430100807424229132762647324087250976695433793667439792290471003846737388633511157969325164670378292974736216897315693944594270422046515672229190044752274705476906573059229595827750225314633533737737449613820534282950300815018947236369319502231476306893005803503229219292553406873108121481715451433771957753231524276428923528302634675892377018862179590331185789520858896795282412314063355091006076571747243068234148537809204596098145580539645414892698977292619514300981533000584095686138874541286071372043679761470941225804074258332311067556090993511997155622859877673176229689646791181702368477438725136942130436090565213084517136326453493692221716453262512155455173871295677988175693883847811005157172097136274993202773176509340417260268132912067468228626985030265584142723187417880923427716812418256883783998157882430932557157641548895544859800550535667916173884464119627856622583445797611796682527033289641544486119586981561631650236260288663776473544232936608158262694166060016857476007144839161279833140021008642113330808065886060169637319601504743501490022806051413773597900419081125959235898669750309300392702632907170622860078448269885818915024277076654794344699263170603485234808012791626048888003241144213618844814724827279975315273661238958620320456286896132323726643938719182548779617095522205355892070605858441796120342344782456291986740610914209272160465974817480231083470871187365341875782654916059552211644242007895639946862381100718891120880958159131548479703774096644874312617017578350679522925522812510082224750726653777436811892381992982878806717539051363829324754521675364398639895288470892884278529581419619701519421973490116733063426302088273944152841781481357234660849181471980933341060837659047013044634653 p &&
  screen 28364494498797317040661575177671551341443154405850332806197092938124662023665870145806657592732113943134216975713122195 p &&
  screen 36152313943265 p &&
  screen 34376737 p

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
    (Nat.ble 1 u && Nat.ble (u+1) (2^78) && Nat.ble (t+1) g) &&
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

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381] : List ℕ).contains p = false := by simpa using out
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
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ))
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
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ))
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ)) :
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ))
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
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^78) && Nat.ble (tail j u H+1) (a*M/b)) &&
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
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,191,1951,37,103,487,16381} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 44 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 44 s out pass
private def e0 : Entry := (572312,199894814129813059729294402160521839503961033505936932214618838607071616979401268305,1824902236527897033010025132828209647188980898261627143967913253069335431226258252625173585,0,[572311,524287,524221,499423,131071,24481,6007,151,127])
private def e1 : Entry := (405782,49108799742015967426288131652477367665722263564972726447484375615615,9426428447934927483356815025844102061343033565908196494321918208022366335,0,[405781,262111,131071,24481,6007,5503,151,127])
private def e2 : Entry := (262112,178270929832997687339361393125394233621621448923937505875243075,23230334707477500137652613172731355241726531222280482561583509844035,0,[262111,131071,24481,15607,6007,5503,151,127,13])
private def e3 : Entry := (524288,8779551067416207233507126914138949855160560112723244216862153001176728653853035,3302084046435234398884337611136843778992531475953416768295041796250723793511048343915,0,[524287,499423,262111,154591,131071,97927,6007,127,43,13])
private def e4 : Entry := (524222,30812733829140489013676068735073322592445630492312958025075462663202491935,6610965780030051269458234425511273388029570031698240354859497524095376613789215,0,[524221,154591,131071,97927,15607,6007,127,43,13])
private def e5 : Entry := (405782,21001794251921074873668017884894792806257712733260585444477305474159944935,5117315607704335068934727573711068474303827883721834244403108163970817685136615,0,[405781,262111,154591,131071,97927,6007,127,43])
private def e6 : Entry := (131072,2976212011030850671881403932484316474543198357420547872355,227402009713910944470229797741804406217066088237336521949943395,0,[131071,71551,15607,12241,8191,6007,4831,127])
private def e7 : Entry := (97928,58131406754664506718981988874105881874898780401640885,2374512323546781851131631910919755684591012447542795773365,0,[97927,15607,8191,6007,4831,127,43,13])
private def e8 : Entry := (1048448,3293269984124185029676685912760284877387297983659242161898819225,1378793874983664256147007016963301903080261328249336404826978746404505,0,[1048447,524287,131071,15607,9661,6121,6007,127,43,13])
private def e9 : Entry := (783488,2128663855531856650285103897456826374012883841958899901534806425,1030349723666838816893796335627386523246902043962248765849561396126105,0,[783487,524287,131071,15607,9661,8191,6007,127,43,13])
private def e10 : Entry := (49209344,1076689188193027863609623517246727829870844410227087620349162181553697077820386347717675230420125,59789219931487773917805807128345624677425995835182976249649224917259460452300153377876762028942725209245,0,[49209343,33554167,12535807,1048573,499423,9661,8191,127,43,13])
private def e11 : Entry := (12535808,2467060944536819792218610668526038374261022365279370178483238779113407164857911285,36210027844596460904396599193821163792325411054097934599344429708203963530077634560198645,0,[12535807,4194271,1048573,499423,9661,8191,6007,127,43,13])
private def e12 : Entry := (4194272,427223264006610698826261193549894249717683150176717857480577422733662818315,2888527866183362659013225011666274360503907810171130953064643521410625062277812235,0,[4194271,1048573,499423,9661,8191,6121,6007,127,43,13])
private def e13 : Entry := (24412448,55859041802455190261915535205544387070035255840150620510095254639431170422834890017133785,1182918237027022954008037095502855164267739609177274495780115544876590224227455283040277110248665,0,[24412447,16777183,4194271,1048447,499423,9661,6121,43,13])
private def e14 : Entry := (1073733344,5412774483382689229734101477004143456822738073988970499858253957022457603402756870121152290909146981394837285055,4103416868135335816897950940554185589041721770561558804168358737330862048622838698987368912879345441638476516729466005695,0,[1073733343,63926143,49209343,12535807,1048447,524287,9661,127,43,13])
private def e15 : Entry := (16777184,4273007735095977492651249405277306519972719357637357533805726920142950006746256135,48455537334173135286603473035818783928859716896764773141345295900758749183457737073234695,0,[16777183,4194271,1048447,499423,9661,6121,6007,127,43,13])
private def e16 : Entry := (12535808,2462614938441707271048018975896668127289992496840215634073884535715786370798736935,36205676727880296026916486725258248795813167269647241762737424379873714992870601972143655,0,[12535807,4194271,1048447,524287,499423,9661,6007,127,43,13])
private def e17 : Entry := (4194272,426840911217083847695472042417516955035989938358952825623534056972822884825,2888180771120702163563661017217180257785810460359452069000218683956582531373576665,0,[4194271,1048447,524287,499423,9661,6121,6007,127,43,13])
private def e18 : Entry := (16777184,34974661390352620824469104545770489715863337494986561764447889098715727065,8633208700873181173422676122554325357936948351134385562440043852630339930867401945,0,[16777183,783487,499423,131071,9661,8191,6007,127,43,13])
private def e19 : Entry := (49209344,1097325533837355596121463281250252022664239677382654508311877346001792462265,25322160946319341683529288158368769815070686406904926663573976327201524228748668345,0,[49209343,783487,524287,499423,131071,9661,8191,127,43,13])
private def e20 : Entry := (1004744,227480830358739405135246836681491578531666437746425021904565743325775,659897362232068872496529827680246303485339471039691793693214436320427577935,0,[1004743,524287,499423,131071,8191,6121,6007,127,43])
private def e21 : Entry := (783488,32756093718303158818191393256091531768108455924232858574557767873095,514580350042863642449550447328036259599537559501758165386885501137487737415,0,[783487,524287,499423,131071,9661,8191,6007,127,43,13])
private def e22 : Entry := (524288,880087937233052420350433178876053290141546361780888036166286905,656782244048546615897328797195149708418311419974751547105294026751545,0,[524287,499423,131071,9661,8191,6121,6007,127,43,13])
private def e23 : Entry := (499424,4067998965909987634299589149710428257559261097716991181255,1252715104605963176461229817247327720157683520618957836271534535,0,[499423,131071,9661,8191,6121,6007,127,43,13])
private def e24 : Entry := (524288,4395403565037471238645765456308342781455367382625084014055,1315082092832221615538989588375284495144019037919261922469117415,0,[524287,131071,15607,9661,8191,6121,6007,127,43,13])
private def e25 : Entry := (131072,13167816888975370187667965998950873708820233466380825,2508324816049647646306297101349612893594575180996785963545,0,[131071,15607,9661,8191,6121,6007,127,43,13])
private def e26 : Entry := (12242,153438601208750364729605625250002724223643765,1553647703519696538650748443450683383913172103285,0,[12241,8191,6007,4831,127,43,13,1951])
private def e27 : Entry := (9662,29791549493107264502171227492928029304175,149699657142146060014132609998066565255636335,0,[9661,6121,6007,127,43,13,1951])
private def e28 : Entry := (524288,249534973880986870135309203471884604314888642064181088645957248381740710325,92318068274063415419550699551949455444177931291974127898986573828291465260628405,0,[524287,499423,391711,262111,154591,5503,751,127,13])
private def e29 : Entry := (499424,811802007749994728624798288913948334457972411020152748299564926830155,176083077158242366145929041826231540061412797364752755454525047976187594315,0,[499423,391711,262111,154591,5503,751,127,13])
private def e30 : Entry := (524222,869616954622917582105623510770144655776681954106603612902535654225025,184826182997120620042298949458052440841799192362682644205666489479108965505,0,[524221,391711,154591,15607,5503,751,127,13])
private def e31 : Entry := (391712,2331435876801470016970127504484084253516797446828408121742508565,352573023585702633130490669885510959770400637064678149493565670736405,0,[391711,262111,154591,15607,5503,751,127,13])
private def e32 : Entry := (391712,1330519117237014836755267688002986638690283738173592360281293035,256587331199543454404967692132992785915445108072528627376745471918315,0,[391711,190753,154591,15607,8191,5503,13])
private def e33 : Entry := (391712,14026693006592886294667168593305552493434705410112611921035,1345128680542604595497673389844420721642360057627028814103817355,0,[391711,154591,15607,8191,5503,751,127,13])
private def e34 : Entry := (262112,8249735617205919847456350273569653240178681865539794249035,900084561285495258316694373876431756500074384085915763135489355,0,[262111,154591,15607,12241,5503,751,127,13])
private def e35 : Entry := (6152192,12097906203095137352368220354087906875102495547664994757177307147549705335539875196665784783445834112250653493363794825,54377905265378433549676121879845627096188952240046195103718635652384236922735241231816560060484712991723106412757762890589065,0,[6152191,4194271,2795521,2096893,1048573,783421,499423,4831,13])
private def e36 : Entry := (783422,954727774647804193222724567239749661972574957855187700317398409633434246175,233947859678117103259399422885112952912751926353439554796266658593438762822605855,0,[783421,524287,499423,131071,8191,5503,4831,751,127,13])
private def e37 : Entry := (811562,368178381861671841425100189878246596109980863901371713651554135012825755269541405,154263582864571093537078594149627778300272792348916285513617096610882699948304485920285,0,[811561,783421,524287,131071,8191,5503,4831,751,127])
private def e38 : Entry := (499424,4137843660321065155723639593186243327837346829368712629440058485,569580061557510035033057733299125448556011688677709645537189290677365,0,[499423,391711,131071,8191,5503,4831,751,127,13])
private def e39 : Entry := (1397762,215541615662557289975946376194829115278883809556240665959996291817275020433894495,146416722323427985389427088061999542140527144889211364725982166049214166138466658626655,0,[1397761,524287,524221,499423,131071,12241,4831,751,13])
private def e40 : Entry := (2795522,121375177614845635185438874338824642774857137461919477752347157334394015616254468891710897315,503071984990581116726073977910229916330378212237136085362933712684153405082832137557107687386299555,0,[2795521,1048573,783421,262111,131071,15607,4831,751,13])
private def e41 : Entry := (98435054,95243905596653470001413575922060352719218888059978715623362486700105913855551717957547409683046903057484985,12023605083752118429137805811462522964143160523828896716948995995488261959502253630227460186757679489027118268943545,0,[98435053,6267367,524287,524221,131071,15607,5503,4831,127,13])
private def e42 : Entry := (49217528,2208476480065508674988886846209468820431796740648206579086533344192666980749073192545026065430720125,122147595976324799958585950184458405931301327422751493992175693708299846798500262200574628499033565705776765,0,[49217527,6267367,524287,524221,131071,15607,5503,4831,127,13])
private def e43 : Entry := (783422,23203516519264109598008638312892649000921937929004796845071472666768444066889955,64365063064267538691397860088132131267852113004432421595446263424371182123134040670435,0,[783421,524287,524221,131071,15607,5503,4831,751,127,13])
private def e44 : Entry := (6267368,40823669257965095933176603081446078106382820917831130879714804385499369286872610849255,384316871330019445891947218610502670027850780051030030874548059653520378963997929057701020135,0,[6267367,524287,499423,262111,131071,5503,4831,751,127,13])
private def e45 : Entry := (1397762,90457363696465885246696053400753701023563516833303303093412641565965164774164245,109406225080705083514162679655820546394379524001705145135695060375879123942506907043605,0,[1397761,524287,499423,391711,262111,131071,4831,751,13])
private def e46 : Entry := (524288,120714289979649275339552518991961113613568831320447796633924810713229173525,78272483694068645150467554650487849063165679970828450025215369706179471270486805,0,[524287,499423,391711,262111,131071,5503,4831,751,127,13])
private def e47 : Entry := (499424,514998415936564995063976887750107162590090963461782359190603318942955,149293199514900512792549795532767070446464779731003152901398222168734817515,0,[499423,391711,262111,131071,5503,4831,751,127,13])
private def e48 : Entry := (524288,555520197216086054552760624495731043394833814999678727907736932786315,156725828994797286369405403136194867002852651901951752372668799206643409035,0,[524287,391711,262111,131071,15607,5503,4831,751,127,13])
private def e49 : Entry := (391712,1629737020572758184072704984943045399161150721440491019833237365,298931365825964188258349726650088342840567574442913427898591418834805,0,[391711,262111,131071,15607,5503,4831,751,127,13])
private def e50 : Entry := (499424,2287725169445106155049676600686016470107141391806496123250498485,381130985637116427142842032857813720948517605405523850240095943613365,0,[499423,262111,131071,12241,5503,4831,751,127,13])
private def e51 : Entry := (49217528,19154645607808805909743216224929443297294621149971890043442122859745370469987654711537822135790786766171715,895561095291163946719498119717530641535197747193243442350127267884604183290493094598522330041296794779759831674435,0,[49217527,2795521,2473453,1048573,131071,15607,12241,8191,13])
private def e52 : Entry := (5591042,419898729408320373031175011229097891819952599675766239518288717497581171892181483663126795856135915,16536298285239463902184096142320235153474826179480922242643949434349415275268292323620643436714519887890155,0,[5591041,2473453,1048573,131071,15607,12241,8191,751,13])
private def e53 : Entry := (1397762,413306421359945924983897206170514281036360986908767592897737229630013323812599095,427739344072624677169826434460439129122504197781562019975471872081361483641716877620535,0,[1397761,1236727,1048573,131071,15607,12241,8191,751,13])
private def e54 : Entry := (5591042,417953264864792320952174798856224212620074116588992291846812615764429680658700271977456715917683065,16534311228941103966870412501682976374515862112984250483784458356829082378727294410425495172289414502279545,0,[5591041,2473453,1048447,524287,131071,15607,12241,751,13])
private def e55 : Entry := (2795522,603687107359610623850788555149507065319185690525485962193495519164753047895092501581422205305,2957286707241299780643785746103986068876236484938001793187432958697509529750773498249341253675194745,0,[2795521,2473453,1048447,524287,131071,15607,12241,751,13])
private def e56 : Entry := (2096894,438764884311116720258618329705796381067662124481098393442829164208938343921257659249225,896815859099611198681192929795719542561132929000831683470484151250019769994361683765706895945,0,[2096893,1397761,1236727,524287,131071,15607,12241,751,13])
private def e57 : Entry := (1397762,413207739546845249800564432760199322025865878987462652796716874007146308606439485,427687945498225802976686425962469016092443881972438118430689668595402707717733658210365,0,[1397761,1236727,1048447,524287,131071,15607,12241,751,13])
private def e58 : Entry := (6152192,1631548494532550330049034117858744528712532986330789318589326495486118430975931710370241439120294815,26157780725388377996846169984714581856543560734190462815153960103884399539971163595280159698493497845547935,0,[6152191,4194271,2795521,1048573,1048447,154591,15607,12241,13])
private def e59 : Entry := (100278272,737958412534273003423994772277753294629611886885397501984224963109531280101386093937266860100176325,282964762617018691619587175211566659713693637962197870376937050931402524925085334220428936628645276247673285,0,[100278271,4194271,2096893,1236727,1048573,15607,5503,751,127,13])
private def e60 : Entry := (6152192,366126068433978823778682928521260158957250638383040597968376336629185189592002272275808590555,4139032549265745577579895822150169993922534282637044968625560814866823929062214548533221728251747035,0,[6152191,2096893,1236727,1048573,131071,15607,12241,5503,127,13])
private def e61 : Entry := (2096894,168866610241805036278042878297514942282616596073184170264982203933590702680968092337445,672773740162772185970802242997684888834324923045634468862485058553420062716228177657881838885,0,[2096893,1236727,1048573,131071,15607,12241,5503,751,127,13])
private def e62 : Entry := (2473454,256808635252317679139498290216841946975588528541949656139975565348094339731441827121045,793590434002511979250271101267137942347047504990475772445861689430091337223998904432615688085,0,[2473453,1048573,1048447,131071,15607,12241,5503,751,127,13])
private def e63 : Entry := (1236728,233540538056385815969448193964645752849404961941697168777866372993689284710202185,320843142765402042913397222937786948992783572192588972762313126398638396292146608175945,0,[1236727,1048573,1048447,131071,15607,12241,5503,751,127,13])
private def e64 : Entry := (1236728,514528567678326385302806049450592715604376201489643069117067313348273777725,305980740268347595173056356531960053322738209159103822778493368033163543494011965,0,[1236727,1048447,524287,131071,15607,12241,5503,751,127,13])
private def e65 : Entry := (1048574,398608081716876270439632208205379225408322389424395106319907551293528647615,259429237629163140218817267624776485831378770086356142270940253102453812597401535,0,[1048573,1048447,154591,131071,15607,12241,5503,751,127,13])
private def e66 : Entry := (1236728,769108667800818374640595978189458329912945016614538970568371636187715,291841876860106037952377522690188491476191175289837085497400791869463638595,0,[1236727,524287,131071,15607,12241,8191,5503,751,127,13])
private def e67 : Entry := (1048448,616093657118371732002369554966747930929205927406528496854490268900715,247411708702363250073020445524323519517838786699978105740792727928769682795,0,[1048447,524287,154591,131071,15607,12241,5503,751,127,13])
private def e68 : Entry := (572312,229138297407847966126043995971801900917937630300381933692005572201315,135053505250297071776198896270837837085492956587267806264521551316987988835,0,[572311,524287,154591,131071,15607,12241,8191,751,127])
private def e69 : Entry := (2473454,470486018221017926449223319207172027608555049072767504335955168365085860430825561307545,1007697362757097538928638476554211607160631976803934073252121938486848270211203582870550788505,0,[2473453,1397761,1048447,499423,131071,12241,751,13])
private def e70 : Entry := (1397762,354925184208938637032203852264410141310464521902070462370212341522653037308826845,407405098361318181072629427991642294056378664483996289095496028623486385312841433765085,0,[1397761,1236727,1048447,499423,131071,12241,751,13])
private def e71 : Entry := (1236728,462449951679278095915610081531399192460454176092718025949236592794025119965,291469785150192472870991126517081456741444828181639271016644496894309102423691485,0,[1236727,1048447,499423,131071,12241,5503,751,127,13])
private def e72 : Entry := (196870112,11242855080035578870078556972020235846928035199190816011230025429458658737763824472036813196224314535,7325688520787947815987258721467271871625565773006232930377862156321259404060550016662170414950495726363163815,0,[196870111,16777183,2473453,499423,131071,12241,8191,5503,127,13])
private def e73 : Entry := (49217528,5010621236759903939538649476278098905826867231883276586749489830808277792020484155611424743905,109161478556257571438472164268567126635949930260976640994886826958621976801936371417633670436345340385,0,[49217527,2473453,524287,499423,131071,12241,8191,5503,127,13])
private def e74 : Entry := (2473454,82471695620436643507061820121324042008743018682723760655907039225128087401068825,360512071337937215006553669797863532667025956820725366260618959394498676079936331905305,0,[2473453,524287,499423,131071,12241,8191,5503,751,127,13])
private def e75 : Entry := (109051904,6895117251813435938958966210464073979891867411750482375227918559320323457804650895223747545633007306087431625388289247725955,3613724621988725918967724328791006850337192488947633506503256597839386798627197381844434007126747869970602632567957998905772967774595,0,[109051903,98435053,63926143,33554167,1048573,154591,12241,8191,5503,127])
private def e76 : Entry := (98435054,367098357581057375050818043598460604332706825292561174851842342449861825677234907771090942781078920468099801105774205,33137657597673705143574838201503066391580461360198670778842406792657133169213905252478115921798704145223422947217693201610365,0,[98435053,63926143,33554167,1048573,154591,12241,8191,5503,127,13])
private def e77 : Entry := (100278272,3293085895483534694653114338025239271200928099301348297049725801605339150561152201348759284633355162950776750347467955878145,3322587707774443384162670519169217889415929577343981793626566288527477559247498511208459683218116910332669252209430538395125662333185,0,[100278271,98435053,63926143,33554167,1048447,524287,154591,5503,127,13])
private def e78 : Entry := (33554168,6107045345675950892900994329720048335739685460247309981072371497722389662059532090538435220355,106984668951562897883310742441069388058654760412544046163685133364787170224154418020493170354597073795,0,[33554167,6152191,1048447,524287,499423,154591,12241,5503,127,13])
private def e79 : Entry := (100278272,25510851827530586269593051797721695173111267316429135575296298419457031927174478779295,25981959107600290870765099791472610549892184351536575329786060653608143383163641906030981501855,0,[100278271,2096893,524287,499423,154591,131071,5503,751,127,13])
private def e80 : Entry := (2096894,2838196560195288081481431751425653007870870794714252723433283037988636653309025,259098594825196885083560124321176324927782055112782861301887231916953807302517630225505,0,[2096893,524287,499423,154591,131071,12241,5503,751,127,13])
private def e81 : Entry := (1048448,60280249910322433810530967095389599138548954389099982272264220126701005365,123563097795260361441218089965094225088157600370063165503383926560369941290527285,0,[1048447,524287,499423,154591,131071,12241,5503,751,127,13])
private def e82 : Entry := (1048574,60301657597106496153668173176859962200155638677445234385215684177202605855,123577947330165037410095480504945645209881548130557141792937357849454278994390815,0,[1048573,499423,154591,131071,12241,8191,5503,751,127,13])
private def e83 : Entry := (1397762,119629493571337936434578626958392793599480029778253923411373056133971430475,164730958395990372492303796613181275880848775046196765575346603665182168968186955,0,[1397761,524287,499423,154591,131071,12241,8191,751,13])
private def e84 : Entry := (1048448,564496240762668662771712866256821056260043262174524231762635973088715,235678355166655594056724828128666598805916607449856978150104668932035204555,0,[1048447,499423,154591,131071,12241,5503,751,127,13])
private def e85 : Entry := (524288,169902276063986850295286360875897314338764193216286610725905162711115,117853451624412451407861427392223188285299686460129282170089595907442094155,0,[524287,499423,154591,131071,12241,8191,5503,751,127,13])
private def e86 : Entry := (1048574,2599826406806106364357971495074464944408802704070882976700909193764717525,100407035810488702052780817412849125608774414638423956353391641965847401470542805,0,[1048573,405781,154591,131071,12241,8191,5503,751,127])
private def e87 : Entry := (524288,93799494938399063435668776833932967718648961690811165752911329083065,95755885198730753178634980504789962748205813651909744341492334788181081785,0,[524287,405781,154591,131071,12241,8191,5503,751,127])
private def e88 : Entry := (1048448,82277485616115165414081554774396699653639899559083398813074263861260200095,144814528904429858370882946679468659056244012160778035131812646707786308273842335,0,[1048447,783421,154591,131071,15607,5503,751,127,13])
private def e89 : Entry := (1397762,155708820845858816148182774718642833789743604341011510191232182330361592545,193062787852876476604295418303110021156162101357399341277029336604446479449275105,0,[1397761,783421,154591,131071,15607,8191,751,13])
private def e90 : Entry := (67108352,1024403022636519341983652082769274040669110849923976140408934448924684345259915500585405,128709020797244186662478597315653153718898004785615676241722667649343122782528741031556260823485,0,[67108351,16777183,1236727,391711,15607,8191,5503,751,127,13])
private def e91 : Entry := (1048448,340973842495877760544698176169801931245369476883756720438077981192715,184848924019690381507366979796901868926469946760143058625965664320698970635,0,[1048447,391711,154591,131071,15607,5503,751,127,13])
private def e92 : Entry := (524288,82364816797852939248713997915601040197397586158854997465497313586315,92435657527286940636343956095804833390578778876791219563632363152077597835,0,[524287,391711,154591,131071,15607,8191,5503,751,127,13])
private def e93 : Entry := (783422,210215837984574482368588776700178447288410154708738016163560345331425,138122889287135981476300610979351993048999150324983556757578253080781678305,0,[783421,154591,131071,15607,8191,5503,751,127,13])
private def e94 : Entry := (405782,527266883877743375503815742010446861123189760782455265552908615,182640205076095255420475770913240196205905951610300740513292022858055,0,[405781,154591,131071,12241,8191,5503,751,127])
private def e95 : Entry := (524288,812699228183804135533388693555929461354042326365043943668373525,235979223272481346289340754014579200968517041586249095796728616638485,0,[524287,154591,131071,15607,12241,8191,5503,751,127,13])
private def e96 : Entry := (499424,752812051088754984120166562463606039990230213977101688485826485,224788048577234322819107525825021769155633625209340079326951833456565,0,[499423,154591,131071,12241,8191,5503,751,127,13])
private def e97 : Entry := (262112,181224785532919067929104369180889832996625805394116148674026165,117974983532251149002827448278357786756221249596525064989931725249205,0,[262111,154591,131071,15607,12241,5503,751,127,13])
private def e98 : Entry := (262112,6108772921051953087650137549604232313446883080492471622635,763142637878344463796905694887527648803754743785376024412363755,0,[262111,131071,15607,12241,5503,4831,751,127,13])
private def e99 : Entry := (190754,3653065459477185560762770266728819406588804990295975682325,555382061810484266217942596903146230384312862265573870553817365,0,[190753,131071,15607,12241,8191,5503,4831,13])
private def e100 : Entry := (154592,2408589812381320439720967305836688439664258059360611936235,450095507369973595167037813286576247300652203061012567156402155,0,[154591,131071,15607,12241,8191,5503,751,127,13])
private def e101 : Entry := (154592,931186450391801798313904324437563093600078704720785787155,336279594648849892454642994573281291585560255809109396158761235,0,[154591,97927,15607,8191,5503,751,127,13])
private def e102 : Entry := (131072,458560276762712475042223791208302036539084471215004632755,285116874528396894087770387291074850213860886398016557651642035,0,[131071,97927,15607,8191,5503,4831,751,127,13])
private def e103 : Entry := (154592,44575288498356222586503227775739963373889070559975445,3433982401675226367137183765185100039678130197076489590805,0,[154591,15607,12241,8191,5503,751,127,13])
private def e104 : Entry := (97928,20094650239332029050666689337978786439668122172864845,2175285719407015236686760513699253459681095638226736331085,0,[97927,15607,8191,5503,4831,751,127,13])
private def e105 : Entry := (6122,4077519791303623988451472757086841475,14195170211457398109164739140280863517315,0,[6121,5503,4831,751,127,13,1951])
private def e106 : Entry := (783488,10005556760067938622416109385889246326041740200006676587023934155,5965590212645743198795757085527391321409342728307520356422731794719435,0,[783487,524287,131071,52813,8191,5503,751,151,1951])
private def e107 : Entry := (6122,1856021196130944518219300835990536625,9699494280277555611333637735886385938865,0,[6121,5503,3301,751,151,1951])
private def e108 : Entry := (52814,4012960506086733751003524937289918705706815394075,145366193145811767612937650384406775145572948259049755,0,[52813,12241,4831,751,43,1951])
private def e109 : Entry := (12242,8797779927862283261144051800122874405665,104232586284107483890495488381828774139798305,0,[12241,4831,3301,751,43,1951])
private def e110 : Entry := (6122,1414214869165199608257944181730927185,8515038500458090343149700872627136193105,0,[6121,4831,3301,751,43,1951])
private def e111 : Entry := (4832,458238112115095149519445009391145,1391118853203412897100098165761662505,0,[4831,3301,3061,751,43,1951])
private def e112 : Entry := (3302,154427735816261731132670736375,287956707349081535313619988772855,0,[3301,3061,751,151,43,1951])
private def e113 : Entry := (4832,266402657684017891689648782325,421423463557531928839775269846005,0,[4831,3061,751,127,43,13,1951])
private def e114 : Entry := (131072,3173627800426997641587025322573354857150329763665,1286017896962892987660267625458022054318524291071457105,0,[131071,48991,15607,8191,6007,5503,1663,151,127])
private def e115 : Entry := (1048574,18009551364204253505830912031248620088404205354518549165,48272291913487954953725707191616237124595525711483589779231405,0,[1048573,499423,8191,6007,4831,1663,1531,127,43])
private def e116 : Entry := (8192,780749341174329905262339533673890295,11265285161491222784341153189025712996855,0,[8191,6007,4831,1663,1531,127,43,1951])
private def e117 : Entry := (16777184,759223276050763104194199310177903315361644707343785,8725684790438454650526474324686104950641737417041967345065,0,[16777183,131071,6007,5503,4831,1663,1531,127,1951])
private def e118 : Entry := (154592,3761252818187038468704866565484004454825,1170008408777401194831134161785330363865969065,0,[154591,6007,5503,1663,1531,127,1951])
private def e119 : Entry := (5504,221907396039820148884102391419905,1259932110777084062047038923380511745,0,[5503,4831,1663,1531,751,127,1951])
private def e120 : Entry := (6152192,607691237713181945866758001370135144699187823172605199025,6143557348561195208641245149278743430212779229603216332568150705,0,[6152191,1048573,131071,15607,6121,1663,151,127,43])
private def e121 : Entry := (524288,1157219872103950446338521406097708602040956475,952338706216732474277485650360101091406390918821435,0,[524287,131071,15607,6121,1663,751,151,127,43])
private def e122 : Entry := (6122,66438384172170350354314344289245,887965931066961464144111724621747165,0,[6121,1663,751,151,127,43,1951])
private def e123 : Entry := (3062,34548701816663959242258946005,145068768349446408126794923153365,0,[3061,1663,751,151,127,43,1951])
private def e124 : Entry := (3062,73186223442977882716979115,87233173992451237598794301355,0,[3061,751,151,127,43,13,1951])
private def e125 : Entry := (131072,35204665180367263016294075507933718075,1846476136618256879426956062330460695963195,0,[131071,15607,8191,4831,1123,1117,127])
private def e126 : Entry := (524288,292796345722188602838497082655349604165,173618196470084495765254367661586623092948805,0,[524287,131071,8191,6007,4111,151,127,13,1951])
private def e127 : Entry := (8222,29588717765448769030697014575,2535754825623769285553943945434415,0,[8221,6007,151,127,13,1951])
private def e128 : Entry := (3302,9897827208230204097855,41230920242795792576562495,0,[3301,751,257,151,1951])
private def e129 : Entry := (384,77942315577293475,24785815771238677155,0,[383,151,127,43,13,47,1951])
private def e130 : Entry := (4,49294649,317730105,1,[5,7,11,47,1951])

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
  apply exclude e2 [e0,e1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, b1, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b5 : excluded e5 := by
  apply exclude e5 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b6 : excluded e6 := by
  apply exclude e6 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b7 : excluded e7 := by
  apply exclude e7 [e3,e4,e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, b4, b5, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 [e10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 [e11]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b11, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 [e13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b13, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 [e14]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 [e15,e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b15, b16, by simp⟩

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
  apply exclude e21 [e18,e19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b18, b19, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 [e12,e17,e20,e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b12, b17, b20, b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 [e22]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b22, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 [e8,e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 [e23,e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, b24, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 [e6,e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b6, b7, by simp⟩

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
  apply exclude e29 [e28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b28, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 [e29,e30]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b29, b30, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 [e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 [e35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b35, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 [e36]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b36, by simp⟩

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
  apply exclude e41 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 [e41]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b41, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 [e42]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b42, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 [e44,e45]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b44, b45, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 [e46]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b46, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 [e40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b40, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 [e43,e47,e48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b43, b47, b48, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 [e39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b39, by simp⟩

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
  apply exclude e55 [e54]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b54, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 [e55,e56]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b55, b56, by simp⟩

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
  apply exclude e61 [e59,e60]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b59, b60, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 [e61,e62]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b61, b62, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 [e57]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b57, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 [e58,e63]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b58, b63, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 [e64,e65]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b64, b65, by simp⟩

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
  apply exclude e70 [e69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b69, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 [e70]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b70, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 [e72,e73]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b72, b73, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 [e75]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b75, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 [e77]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b77, by simp⟩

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
  apply exclude e81 [e78,e80]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b78, b80, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 [e76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b76, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b83 : excluded e83 := by
  apply exclude e83 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b84 : excluded e84 := by
  apply exclude e84 [e71]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b71, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b85 : excluded e85 := by
  apply exclude e85 [e74,e81,e82,e83]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b74, b81, b82, b83, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b86 : excluded e86 := by
  apply exclude e86 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b87 : excluded e87 := by
  apply exclude e87 [e86]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b86, by simp⟩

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
  apply exclude e90 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b91 : excluded e91 := by
  apply exclude e91 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b92 : excluded e92 := by
  apply exclude e92 [e90]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b90, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b93 : excluded e93 := by
  apply exclude e93 [e88,e89]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b88, b89, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b94 : excluded e94 := by
  apply exclude e94 [e87]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b87, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b95 : excluded e95 := by
  apply exclude e95 [e53,e66,e67,e68]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b53, b66, b67, b68, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b96 : excluded e96 := by
  apply exclude e96 [e84,e85]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b84, b85, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b97 : excluded e97 := by
  apply exclude e97 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b98 : excluded e98 := by
  apply exclude e98 [e49,e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b49, b50, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b99 : excluded e99 := by
  apply exclude e99 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b100 : excluded e100 := by
  apply exclude e100 [e91,e92,e93,e94,e95,e96,e97]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b91, b92, b93, b94, b95, b96, b97, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b101 : excluded e101 := by
  apply exclude e101 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b102 : excluded e102 := by
  apply exclude e102 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b103 : excluded e103 := by
  apply exclude e103 [e32,e33,e34]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b32, b33, b34, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b104 : excluded e104 := by
  apply exclude e104 [e101,e102]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b101, b102, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b105 : excluded e105 := by
  apply exclude e105 [e37,e38,e98,e99,e100,e103,e104]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, b38, b98, b99, b100, b103, b104, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b106 : excluded e106 := by
  apply exclude e106 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b107 : excluded e107 := by
  apply exclude e107 [e106]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b106, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b108 : excluded e108 := by
  apply exclude e108 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b109 : excluded e109 := by
  apply exclude e109 [e108]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b108, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b110 : excluded e110 := by
  apply exclude e110 [e109]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b109, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b111 : excluded e111 := by
  apply exclude e111 [e110]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b110, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b112 : excluded e112 := by
  apply exclude e112 [e107,e111]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b107, b111, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b113 : excluded e113 := by
  apply exclude e113 [e105,e25,e26,e27]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b105, b25, b26, b27, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b114 : excluded e114 := by
  apply exclude e114 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b115 : excluded e115 := by
  apply exclude e115 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b116 : excluded e116 := by
  apply exclude e116 [e115]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b115, by simp⟩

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
  apply exclude e119 [e117,e118]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b117, b118, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b120 : excluded e120 := by
  apply exclude e120 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b121 : excluded e121 := by
  apply exclude e121 [e120]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b120, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b122 : excluded e122 := by
  apply exclude e122 [e121]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b121, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b123 : excluded e123 := by
  apply exclude e123 [e122]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b122, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b124 : excluded e124 := by
  apply exclude e124 [e2,e112,e113]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, b112, b113, by simp⟩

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
  apply exclude e127 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b128 : excluded e128 := by
  apply exclude e128 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b129 : excluded e129 := by
  apply exclude e129 [e116,e119,e114,e123,e124]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b116, b119, b114, b123, b124, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e130 := by
  apply exclude e130 [e125,e126,e127,e128,e129]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b125, b126, b127, b128, b129, by simp⟩

private def baseSet : Finset ℕ := {31,47,61,1951}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 7 (insert 11 baseSet)))
    (odd : Odd a)
    (balance : (2^a + 1)*268435456*(∏ p ∈ X, (p+1)) = 2^a*317730105*(∏ p ∈ X, p)) :
    State 1 [5,7,11,47,1951] 4 49294649 317730105 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [5,7,11,47,1951] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*105910035 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*105910035*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*105910035*(∏ q ∈ X,q)) = 2^a*317730105*(∏ q ∈ X,q) by ring, ← balance]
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
    have value : Nat.factorization (2^a*105910035) c = if c = 3 then 1 else if c ∈ [5,7,11,47,1951] then 1 else 0 := by
      rw [show (105910035:ℕ) = 5*7*11*47*3*1951 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 5).factorization,(by norm_num : Nat.Prime 7).factorization,
        (by norm_num : Nat.Prime 11).factorization,
        (by norm_num : Nat.Prime 47).factorization,(by norm_num : Nat.Prime 3).factorization,
        (by norm_num : Nat.Prime 1951).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [5,7,11,47,1951] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*268435456*(∏ p ∈ X, A p) = 2^a*317730105 := by
    have h : ((2:ℚ)^a + 1)*268435456*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*317730105*(∏ p ∈ X,(p:ℚ)) := by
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
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 1 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [5,7,11,47,1951] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num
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
        rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num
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
    have eq : (2:ℚ)^a * (268435456 * ∏ p ∈ X, A p) < 2^a*317730105 := by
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

private lemma force_prime {R : Finset ℕ} {e p q : ℕ}
    (prime : ∀ x ∈ R, Nat.Prime x)
    (balance : (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x))
    (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬ q ∣ 10395) (div : q ∣ p+1) : q ∈ R := by
  have d : q ∣ 2^e*10395*(∏ x ∈ R, x) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hp)) _
  rcases pr.dvd_mul.mp d with left | right
  · rcases pr.dvd_mul.mp left with pow | bad
    · exact (high (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two |>.mp (pr.dvd_of_dvd_pow pow))).elim
    · exact (miss bad).elim
  · have nz : ∀ r ∈ R, r ≠ 0 := fun r hr => (prime r hr).ne_zero
    have pos := pr.factorization_pos_of_dvd (prod_ne_zero_iff.mpr nz) right
    rw [Nat.factorization_prod nz,Finsupp.finsetSum_apply] at pos
    by_contra out
    have zero : (∑ x ∈ R, x.factorization q) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [(prime x hx).factorization]
      simp [show x ≠ q from fun e => out (e ▸ hx)]
    exact (ne_of_gt pos) zero

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h103 h487 h1951 h16381 h191
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h61 := f 1951 61 h1951 (by norm_num) (by decide) (by decide) (by decide)
  have h31 := f 61 31 h61 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h31,h47,h61,h1951]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*268435456*(∏ p ∈ X, (p+1)) =
      2^(e+13)*317730105*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet,prod_insert] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 7 (insert 11 baseSet)) := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    refine ⟨pr,by omega,?_⟩
    simp [miss,show p ≠ 5 by omega,show p ≠ 7 by omega,show p ≠ 11 by omega]
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₅ : p ≠ 191 := fun e => h191 (e ▸ mem)
  have absent₃ : p ≠ 103 := fun e => h103 (e ▸ mem)
  have absent₄ : p ≠ 487 := fun e => h487 (e ▸ mem)
  have absent : p ≠ 37 := fun e => h37 (e ▸ mem)
  have absent₂ : p ≠ 16381 := fun e => h16381 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
