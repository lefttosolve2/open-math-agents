import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-
# The branch with 103 but without 37, 151, 383, 751 or 1213

We use the split of @PastaPastaPasta. Since 13 divides 103+1,
13 belongs to the set. Removing the three fixed primes leaves only
5, 11, 47 and 103 as possible factors greater than three outside the
remaining set. At most one further factor of three is available.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace ThreePrimes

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
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213].contains p)) &&
  screen 12639877811420988724015431167964252942036746592501337032412490353698327644115926436136495369270836189775229735019541958720766212691154768627185864698804714678367330192367590769823202906698666485642791843403548247281865363943616874133185480491218735973739779118725319910798676844809504334845313372056510395802206425988343725312390182893873487437341009995167366035829364245091133278887499819038980079558011677567935285254177378298304916576471290818870947599480009376822164320286062544922162575039706124705356510519201448536890029226023987557700065295677914528197044885158785902311244028912100664752756027013115458472412540026040385970914904082563655027787424317868918794697474758854129877740243669149565723459883373609088605519631989910296161800606530360609308435771056019287308621928571129024356715351314022482764481425551117667642641005637031509377997626635274699535295469425423011869248858481982751768896295702034802724743191614029403706191116048340704557008096941597523959082611570460880994112925955577479323992246917641681824531075818377036030078587403270520931739066423173184496286106695707185475700798713505598789102000283939914123123173726807913591107755498069174290561003770780220108837331145288348466555275285651059056687729845435239592391760954112187461785110493065889794957998693934797978751121632083335794015399794522289613045995026394505448614677696561457406997969796454997174819499722597815299863523572404662467304695178438054602688275643703382583009525821405797183058520362339510278208880601656760748074670483990984444058164511961729891507570846544065923274418378929492269137695171056625221256970471426968866158056574981848712917767392426204854660080480170048451994021354169957524977598633864692998835555962739917770596347541734468795105991397513675379128591862800428419355899820869782356115460772596890134267409780927513548358099290309184447081318190590918930170956694834069146622094984659693097805770206758808537689400538570301307564762308800665115276387565346103310779685097210938137813046289270407182168216661985635474586249590440849511100956639431013747637023222676809885731322870167959388877752310504596370672739668970503316248228685104435309109020647825027079555484017605126999741949150090180393611505550773906585075283967682192992289917377607836300743702626990490784451128588817308682635036650549641470530775917327356513459988189237828048791504630651929278022173907429152134736589081292718509576515236069050086919294467228822616194573508590566420744433936579102308712426833901092165323947701822846548263424471928436840070479821412362745057369623069810140302572803208002992146199943909679657024575790399114346697820611077409807007724495439997454258385725220949363797462063614305535146158054497002963576274099389667905591824494096486377451300200292122978338846125141641192572941860697260740947483027845199581381412394101106078473870096192666854333981937538530982581310815210192661180293294249834956577038914320179866810153977006273268050439341987102061322437464026013847710897079305727007771747970977343599831774312496841371178900565706442204705771548883945261816009616392629560129181596485986953427115657762027827782841168835088603420311535713210039575270432131904649682279218414349350508887658996952075508218783506164294817426635166683578029819975360329578768920427227955544084485538213568855332116891361180489632644564978251766122916965694476599217205994237674229574587469739515073331197293437846321815020900383701749432170621619038840422396455354756498574450225662116104359200381852229991330514562644063565589981801221541712245435115472573613460718707559965791793251710824095483198736834217971217628906107869506081898213301574974757124810815062791424571623422676529325365162693651012981861495585663585407439256010278786903330951722429052550873590849837842779893187473297001520177868463799560436328288063571587689182707899099702029054885220741955081540659679322242152371493255760088570691632846387461427985956815549905867558633594642141986497361623458878822459484566989817434712300938303499388312692008718773061051961568858635802988331385255846439564417019955299744504996388880982940192605513282709589582987589225920866080111348934738765397772323496604276048813684983940334348914407869885107848658954698538375982849115690689217105787430105818679473378601671488794315673911364023214813008140319301475339972222082124111145571363072872709268812257312156525507586194484510177629192013708210692055506483521217274709676691506966361597336470692627520370974599778110806218095042260035201448650999442740380334452466357990621065672708030783081520377120654215584502036453511311991526120687008669074568510931543614311729316541520150593012936020647946842619830566741797973586990538657475101418145692004078961339434538240565799980778291302718852012305236169242210612118007700645345872867954060367436933843205691398429258556541967221354636799309031431501256071702422233570335823855475384745720535834176963189506918910878963898277850706366259625509059375502924914104415353511514330016077110134023956731104089754493506448278946076974459426334109514920444476197954845818473126801948964542456653452515226973483828436738234223374097821906318541701625243479057811018083642261814108080238196270827066964494322478667720546374102786504425725267459458339638456976883601625215876953419397990217600449443041118947853452915761632887110923596630046563436464848101642694916095519504465490980738188191836890302864518872880875674024473928668561524007623221733106345933382074066113930528039219897273279900557682586702428270628504367992126328681555414135726808503974026483391724510242627169391497547671786947543897806584006027770410274818579054583751843888416215844379314302800293233873808732582099857946341954497853512886526511847766844585436001349320436041136980162191677092441204102169049627900013265721330441011032025929738990790060196299666277063193514396287368558745641346955889002112696050525844727457679678554569470198841647069480204086784667765327196623514558722823811578543867606746047207811425943883188460098932324857020623922944266177331004868599595981082382325009239316600154894216083282796779522127963468680173868921697719812398441693648479819016942422414528200333069973923976645200869737324165921242854505955076935645129539604152928797010480023794027241469776191004781443173028433280325230240182009931147273467276757115132361172348317719158111747747512878174091525657023669515454628338810405560180928128412211525144482985124903242009885888877656106888407340342149272617197275570785116697968729753080584451202879046659665303221505882635869049972507199363468547592441443276965455423423159229020720885621524912941516124827434008985455502435431602973547631539572255397206787124165162472771021030262346604272192933282388291803635543462446397094843192591887329012883932817333570770382239872282324411526981580787291314664435204325510577769345890711036588736155903203231143404051653951085027970836119564854667923431259838738824359222171186835677943054628562284674543695678540883017750221102225287238851176414745020956073461343915401751220302981811805845140335218480788847256341750046664008306592431147127035584169127631908530132900836829247796486367122363795919743530299977718859066384008795081749162323500989409003127069302928018246821268876536399883887335752742594077462507583841665974265726898733837400863481550521329406111177743621855186617956639317164880933207338005429388986104229445498648657881061602308724537072776374451771676900308470768528203347095353318164663780948911649314979801593187389217452040773247113555055073115885415086440726663287472918270868614782741376349054169859957906549509388515124131998630363193349908369805933595939011581997133676020484862921594027065858738254984633101278820847850590376662238263785800451773478222091549471550865458701927353430175388834650224132326595767950962491199887556991983512918657111480173648444139294274234211886979371746524400113179911576223598242898782088505264292711682128543834278250862557749172725053086583443702805310963134546021983742601132384742912889323669328966039187071363021642505659533110521258912079503658952735345061834871292436104836102667327868076668696835933950301936738856893802837367706941465888564430599336381664496634430323291368165523479297303715186479858794756118069708551670008199956409591378249699633356962470552521247866316359972624304387837314404210805584195210542289384898663108752145874565220185603246931248031538949865938443131969945353401546688422841868706028396043905678323759428700832495279265630093123999089321317331422114688964776370811582300240710986984648533876552706627343526209453236794916202079787478566493832868428799658869112849350105076735535297067471160360717388026304030849649166360919239909394998425376406909739806287885850258311207079277137389101807308819308868586335760321704748213459901412772145413634222807936574211874705562441815889859701808559982366184935377956493777138156803178431967355792798264553845564062418846911529354686930272474394007345714380822484674373438723662852774834514113164547139610932937570301362346185192694953737603429297485786132259253061205420353588951810703 p &&
  screen 20233796307212147220993565275834061212398964671408748756751285139895318877163826853102811739934559954404011499809290432544265839125558613507070540644526269749830895193617963741781367999696529101968832332178217230017112381846478189884993045618700401444585594309717628697312064496853691891420080567939703155484608713673795 p &&
  screen 111736158357995401165 p &&
  screen 254231 p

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

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213] : List ℕ).contains p = false := by simpa using out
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
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ))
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
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ))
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ)) :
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ))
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
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ))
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
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,13,47,103,37,751,151,383,1213} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 44 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 44 s out pass
private def e0 : Entry := (262112,86540423824652945419094970488261654405595,16621905114267020303538234349891893823559229915,0,[262111,131071,15607,5503,911,823,127,47])
private def e1 : Entry := (912,316038018034095555,352513537767707301315,0,[911,823,127,61,43,47])
private def e2 : Entry := (13184,17489545369813396823554713814635,557754687940306912977143940499998315,0,[13183,8191,6091,1951,607,43,47])
private def e3 : Entry := (249728,36029230298823286048033153697923719482655,16494010070030871921566893154872802356287229215,0,[249727,131071,13183,8191,5503,1523,607,47])
private def e4 : Entry := (5504,988045570346859663870495,4666625657750911880533789215,0,[5503,1951,1523,607,47,103])
private def e5 : Entry := (19424,322101284934361203021795,11150093875275497226037827555,0,[19423,1951,1031,127,47,103])
private def e6 : Entry := (16382,5193604729261178058615545,31515445484626466360578976505,1,[16381,823,607,127,61,43,47])
private def e7 : Entry := (131072,10796196699734000142086917349554082955,2525427360982259902684198967924135996773515,0,[131071,52201,31231,8191,6143,823,127,47])
private def e8 : Entry := (283112,20916711995775636925055033693591569796110695,2824457156178086539534377880851083445074465069415,0,[283111,262111,131071,24571,607,127,61,47])
private def e9 : Entry := (262112,10045730034556085778669919679652681675251775,1830558227040449028400678158827183500769586389055,0,[262111,183487,131071,24571,823,607,127,43])
private def e10 : Entry := (524288,2077662618892544477389912924209364835075349270045,809286348296436291821763251723167715192393520865332765,0,[524287,262111,154723,131071,24571,607,127,61,43])
private def e11 : Entry := (262112,6906999155124230310362870981578541127709155,1543594154149227983569615976980485335689028186595,0,[262111,154723,131071,24571,607,127,61,43])
private def e12 : Entry := (154724,48819149454465102826776162319970598525,5889085746684526721769082476433592392875645,0,[154723,131071,24571,8191,607,127,61,43])
private def e13 : Entry := (183488,64970831807461911134945223715121884065,6983904632161370672732842798765345600793505,0,[183487,131071,24571,8191,823,607,127,43])
private def e14 : Entry := (131072,561524209184981515372307794296735,38062122287471977157688788844797427615,0,[131071,24571,8191,823,607,127,61,43,47])
private def e15 : Entry := (131072,253335993942917366060954322445035,32504070325099690557966051700394140395,0,[131071,20983,8191,6143,823,607,127,47])
private def e16 : Entry := (499712,173771444504994399728178333033437273325,30066579414116777293369364678807724937387245,0,[499711,262111,19423,6143,823,127,43,47])
private def e17 : Entry := (1048448,45076449315381796762968086550233972335954635,19606448745982643576537633254732098148689508813515,0,[1048447,524287,155383,6143,823,127,61,43,47])
private def e18 : Entry := (770048,28141423867340787740038509841715263809250635,14400238674437235967275479709424213129613523805515,0,[770047,524287,155383,8191,6143,823,127,61,43])
private def e19 : Entry := (524288,60829832787503624363971180705886165685,18700467211010803194188769918490966304152245,0,[524287,155383,8191,6143,823,127,61,43,47])
private def e20 : Entry := (499712,56306479128718629584653436291456613045,17823881138539424923698784071966383417506485,0,[499711,155383,8191,6143,823,127,43,47])
private def e21 : Entry := (1572608,41186886582999830755046541995141565531677006005965,38200618763536082789774863381419686167554584521973204685,0,[1572607,1048447,770047,131071,19423,823,127,61,43])
private def e22 : Entry := (9239072,349168205166809453266457877568210726345702117849681242643244417515545,8637901901142969624728701285417785999476141542567545672785201526040058101785,0,[9239071,7995391,4194271,1685503,1048573,19423,8191,127,43])
private def e23 : Entry := (7995392,138985828052655841315857138615407087695453104610643443178057415,934931867191297655871320967813515666182903188271585495206736859803335,0,[7995391,4194271,1685503,1048573,19423,8191,6143,127,43,47])
private def e24 : Entry := (2069504,1669944435647683322033684915115401874173451813074639385,57696547823995048151325327256082385777752439712027138479495705,0,[2069503,1685503,1048573,131071,19423,8191,6143,127,61])
private def e25 : Entry := (33554168,6425379256111715530374573428026442023098776695464951348932771375040149952765,468044099706338840628591329840770689950106314975839528361810196587448571644160612605,0,[33554167,15990781,1572607,1048573,19423,8191,823,127,43,47])
private def e26 : Entry := (1572608,12214191001970406116422337198862243236049337934055,26012041784696300074410286446219171025440936884620714215,0,[1572607,1048573,131071,19423,8191,823,127,61,43,47])
private def e27 : Entry := (1685504,14278477648761221675339822263216983989165309063655,27879422172374259979968778617901199359340111955395637735,0,[1685503,1048573,131071,19423,8191,6143,127,61,43,47])
private def e28 : Entry := (4194272,56730396910049199131139980117777078499220745253069813945,145457060454054455652784363856674828082918000004019292219668665,0,[4194271,2096893,524287,19423,6143,823,127,61,43,47])
private def e29 : Entry := (7995392,138861986797836979311892930127407651079139214611721923575503725,934819522685701857100381999861885686225438094471037302784849162099565,0,[7995391,4194271,1685503,1048447,524287,19423,6143,127,43,47])
private def e30 : Entry := (31981568,7239716301738436109894871105221505500945196627846697441505895,1869423027037807761213714314060910024539722999216369322372662648320615,0,[31981567,2096893,1685503,524287,131071,19423,6143,127,43,47])
private def e31 : Entry := (67108352,79393113807939067685427251404586917851054103122769571262759015,3922693865060948811859472870785968220576257081905487540101358942421095,0,[67108351,2096893,1685503,524287,19423,6143,127,61,43,47])
private def e32 : Entry := (4194272,31991150346819795417807098168999759301996313571473794195,116919800755923238413278600116227672445967694947131078740845715,0,[4194271,1685503,1048447,524287,19423,6143,127,61,43,47])
private def e33 : Entry := (2096894,2054084925799089138804519659396243400765322168261201305,58453140430480087520843313089096291765182206338306353856040345,0,[2096893,1685503,524287,131071,19423,6143,127,61,43,47])
private def e34 : Entry := (511705022,28585575263973570615672689615033818439464956212322786988193507656773781325408040602699435440977245655,8693846463322745839908053932240582271862874425148786402223712985285914015370087645792542446220046427579250135,0,[511705021,135244201,33554167,16777183,1048447,19423,823,127,47])
private def e35 : Entry := (106450112,373749722928025169563124942691717057997925468042271502678705867216957257747948349515,52267300497038796731118230356562563421587237538117042973245321115507500088907275795504015435,0,[106450111,33554167,16777183,7995391,1572607,1048447,19423,127])
private def e36 : Entry := (16777184,678207424898928267565523618059393949011376893286560272071907113947635,14633138727839088128899894053629015533191423922061667578650864809215682400755,0,[16777183,7995391,4194271,1572607,1048447,19423,823,127,43,47])
private def e37 : Entry := (255852512,18504702351202570429768920299247297585736388340731571710188867392198585,2380710995710110000232890971002021023922193131960034120725314514123066733582265,0,[255852511,67108351,1048573,1048447,19423,6143,823,127,43,47])
private def e38 : Entry := (100646912,232312207155851128836071083755381690981957258353693952159395175,13955354629577490122689356293046117776825674501085034799370906574663015,0,[100646911,7995391,1048573,1048447,131071,19423,823,127,43,47])
private def e39 : Entry := (67108352,108694322943684275173897514049852447010865906251204674752559975,9305013214078285908371995500962744211340545068795647351396580642208615,0,[67108351,7995391,1048573,1048447,19423,6143,823,127,43,47])
private def e40 : Entry := (1577046272,247378070099546442237501675449291801756582718281415108065549775,182734203024281942876358338517429052682140376064634795961771168826187215,0,[1577046271,6681511,1048573,1048447,6143,823,127,61])
private def e41 : Entry := (7995392,3685843524950589818470845787819430648515957515841147545,138656561745620688971660106816851217389331248338908630781235865,0,[7995391,1048573,1048447,131071,19423,6143,823,127,43,47])
private def e42 : Entry := (11184128,12072228768011460969725524509322902577611507338431376025,193955817288530789712041104115262124815020194320814725390346905,0,[11184127,1048573,1048447,131071,19423,6143,823,61,47])
private def e43 : Entry := (6681512,230335184607326096353211314909480844518366934211044145,115871174095868961904643023956922981546519490844181322034127665,0,[6681511,1048573,1048447,131071,6143,823,127,61,47])
private def e44 : Entry := (1048574,2630002999013048164305442257215232596582329118055,17342061413334343370031572791981182332337624056022855015,0,[1048573,1048447,131071,19423,6143,823,127,61,43,47])
private def e45 : Entry := (1572608,12209742406977574087925371840059654139976985167565,26008916091716534494131778706565161609263707871430919885,0,[1572607,1048447,524287,131071,19423,823,127,61,43,47])
private def e46 : Entry := (1685504,14273567006529441177986313630448834640790068077005,27876072088790456890667913474410135264499526842002121165,0,[1685503,1048447,524287,131071,19423,6143,127,61,43,47])
private def e47 : Entry := (1132448,4163283402772377992747295216816123020735501205165,18729230507886658483827205653360055989147866051644391085,0,[1132447,1048447,524287,131071,19423,6143,127,61,47])
private def e48 : Entry := (7995392,6897330993340432116535800323154920187464035360529007795,163697496585843790341406954316728125037970985144074301792142515,0,[7995391,1685503,770047,524287,131071,19423,8191,6143,127,43])
private def e49 : Entry := (1685504,3423386075357294644519620276061702992638554717005,20473982646482678625899215475106611426254323915375033165,0,[1685503,770047,524287,131071,19423,8191,6143,127,61,43])
private def e50 : Entry := (1026668,17573310249806930163297233148076052573287215,16195157298540339096792603979488903066273196503855,0,[1026667,524287,131071,19423,8191,6143,823,61])
private def e51 : Entry := (1048574,18284851959244043712066725697586635072243225,16540713467952450977523492166968079771640935646745,0,[1048573,131071,19423,8191,6143,823,127,61,43,47])
private def e52 : Entry := (770048,9237884636926802395323747433869639678094515,12147105431721378500008137318715310163348462693555,0,[770047,524287,131071,19423,8191,6143,823,127,61,43])
private def e53 : Entry := (1048448,18280759278910387348187196981196681023358515,16538725881111132338932599630146096010804802389555,0,[1048447,524287,131071,19423,6143,823,127,61,43,47])
private def e54 : Entry := (1685504,1432394667463079927390350522199954784194651331405,19514262879408617453468659082298435594292771817870695245,0,[1685503,770047,499711,131071,19423,8191,6143,127,43])
private def e55 : Entry := (636452864,8232409979046604816034207657740336980615599523462052098604509645,8074395908587363905433261317281469271742176482254091274895007251546221005,0,[636452863,63963007,25161727,524287,131071,8191,823,127,43,47])
private def e56 : Entry := (63963008,32868054754956225881090147862342630375197641326966265395,12686557603854103340616540391431107870972333865130387943427331635,0,[63963007,25161727,524287,131071,19423,8191,823,127,43,47])
private def e57 : Entry := (33292034,7329822622243422310873567046978118185607523768755,262430793592327801447327865564988327352104966683745884595,0,[33292033,524287,499711,19423,8191,6143,823,43,47])
private def e58 : Entry := (45083264,12717725373277347472836490035473744234803659123405,355377410770367464638211274466026522139547375091498724045,0,[45083263,524287,499711,131071,19423,6143,823,127,47])
private def e59 : Entry := (25161728,3614748108036878299107353975830840128819925320525,198342107397391485059739927352557203431232272509176873805,0,[25161727,524287,499711,131071,19423,8191,823,127,43,47])
private def e60 : Entry := (63963008,21344664601535658299867980686958989194706437822925,504200590200112390561130418092172602896944787022384749005,0,[63963007,524287,131071,19423,8191,6143,823,127,43,47])
private def e61 : Entry := (524288,456941536297224730750135735499657461451955,7882690540176017530900797363891485009404651457715,0,[524287,499711,131071,19423,8191,6143,823,127,43,47])
private def e62 : Entry := (1048448,15945168545581132934226699745144424549819955,15763471626753905880215127008260620201636276708915,0,[1048447,499711,131071,19423,6143,823,127,43,47])
private def e63 : Entry := (4194272,6998081846653753268691142474717240687720155,35727259950915382798496998528219528657962403493595,0,[4194271,283111,19423,8191,6143,127,61,47])
private def e64 : Entry := (67108352,47939004057246646964556377131318154797415493539565,4231438178403925165237179245023762382387693623784263915245,0,[67108351,7995391,262111,19423,6143,823,127,43,47])
private def e65 : Entry := (6681512,86195868209928904612454864625033900832155,52692209948066687733294993507814774645836302890395,0,[6681511,262111,131071,6143,823,127,61,47])
private def e66 : Entry := (7995392,1653934646428550869337933042901943083451155,63053824380276087624879640464176543130789991006995,0,[7995391,262111,131071,19423,6143,823,127,43,47])
private def e67 : Entry := (699008,53332870043058704578392189711217134285,21031391282231757250368527499590490116917965,0,[699007,131071,19423,8191,6143,823,61,47])
private def e68 : Entry := (770048,61810863048069538103763014934084260685,23168809128819479598021956139891529187922765,0,[770047,131071,19423,8191,6143,823,127,61,43])
private def e69 : Entry := (524288,32481589949653681583561241190111499085,15774498740624115800734419222093339969311565,0,[524287,131071,19423,8191,6143,823,127,61,43,47])
private def e70 : Entry := (262112,1193213062242078397361614590584306925,7886271525717264812299941361739099830238445,0,[262111,131071,19423,6143,823,127,61,43,47])
private def e71 : Entry := (499712,29548662639812095931541063815714222925,15035067701804579421005665530313521047450445,0,[499711,131071,19423,8191,6143,823,127,43,47])
private def e72 : Entry := (131072,119341117750715562012539769466035,30087525993633478992869209463697058995,0,[131071,19423,8191,6143,823,127,61,43,47])
private def e73 : Entry := (155384,184055731558634227674061865821515,35668378599909597594807366801944290635,0,[155383,8191,6143,823,127,61,43,47])
private def e74 : Entry := (154724,182298918251903957875748087292615,35516874703885319942731059470451892935,0,[154723,19423,8191,6143,127,61,43])
private def e75 : Entry := (262112,468148414286980038332293615567635,60167935895180969186928774189096747795,0,[262111,19423,6143,823,127,61,43,47])
private def e76 : Entry := (23982272,1094502079788394504375316407598842920916201305,40839686810872006275482236645139746747884055657951065,0,[23982271,16777183,16381,823,607,127,43,47])
private def e77 : Entry := (7995392,2459097435976580458468377101852388615,811545290843846215789296314191239285605051655,0,[7995391,524287,16381,6143,823,607,127,43,47])
private def e78 : Entry := (14915204,92434517206542814244280246282604534635,1513917550327433343695031269054148166909451115,0,[14915203,524287,16381,823,127,61,43,47])
private def e79 : Entry := (16777184,116645063982148700066684956725197032935,1702911572088898765070340362893061576523927015,0,[16777183,16381,6143,823,607,127,61,43,47])
private def e80 : Entry := (127926014,72597796579634310735303060877086695999516880138090645,79672980251232201874178186427454762016956015706160102339721365,0,[127926013,100646911,16381,823,607,127,43,47])
private def e81 : Entry := (499712,3318114517122619974541514420985,96743740584744305975873798742485807865,0,[499711,16381,6143,823,607,127,43,47])
private def e82 : Entry := (524288,13002581539869325031635522638585,101501638987242301944870027518509011705,0,[524287,16381,6143,823,607,127,61,43,47])
private def e83 : Entry := (770048,109847251767336375602575604814585,149080623012222261634832315278741050105,0,[770047,16381,6143,823,607,127,61,43])
private def e84 : Entry := (24572,6499613741583250588671869025,290393163151818305786091422548065,0,[24571,8191,823,607,127,61,43,47])
private def e85 : Entry := (19424,2661838343530711815626937165,229551357612541897085314138624845,0,[19423,8191,6143,823,127,61,43,47])
private def e86 : Entry := (8192,745488616560322216986195,11818532544536986927112914515,0,[8191,6143,823,607,127,61,43,47])
private def e87 : Entry := (131072,614358092562398379929077400344035,54817502436031149095539339700386010595,0,[131071,39503,8191,5503,607,127,61,47])
private def e88 : Entry := (1685504,18677641082439130195589064056199239526595751128275958445,56124576289748908574029162171132883636018396549956820695071405,1,[1685503,1397761,1048447,524287,131071,31231,607,47])
private def e89 : Entry := (1155072,21346655620228664885011707924309282260710622736045,27516887423219340647051373770502347494278549991559245485,0,[1155071,1048447,524287,131071,31231,5503,823,607,127])
private def e90 : Entry := (1397762,30837099670865279160451675115760730931729042861395,33298413761202981290468876158115935501757277530776759635,1,[1397761,1048447,524287,131071,31231,823,607,47])
private def e91 : Entry := (1048574,6933890457027640722958157405380842049676959426695,18737145989838427019347496391222305035096913627577723015,0,[1048573,786431,131071,31231,8191,5503,823,607,127,47])
private def e92 : Entry := (73924512,4921314834073367243938073213246114476289558045963134595394823954472202906165,3201977762557105323012762323196785730688934644395922903765994926866398136487767419445,0,[73924511,33554167,16777183,1048447,31231,5503,823,607,127])
private def e93 : Entry := (1048574,6293068916532004648381361436268131005810576189575,18346788285351303815550864034570817179588893428889938055,1,[1048573,770047,131071,31231,8191,5503,823,607,127])
private def e94 : Entry := (1048448,6290210236602179348784430624373551191815339904685,18344583674586050214437007956960239830215384669297577645,1,[1048447,770047,524287,131071,31231,5503,823,607,127])
private def e95 : Entry := (749544,21478812959572399948333580187369641595155355,17031021532786670552669687389984072312838997717915,0,[749543,524287,131071,8191,5503,823,607,127,47])
private def e96 : Entry := (1048574,39112642852516850254931394599164492423485305,23825543486762890856728049112029288055909435955065,1,[1048573,131071,31231,8191,5503,823,607,127,47])
private def e97 : Entry := (1048448,39105212619541861120936038532495977053106515,23822680530650791723670123975497910945975225758035,1,[1048447,524287,131071,31231,5503,823,607,127,47])
private def e98 : Entry := (770048,22687935950994441245482634083966777739970515,17496910835346040586159346115693248996101266606035,1,[770047,524287,131071,31231,8191,5503,823,607,127])
private def e99 : Entry := (770048,106927315835468572730230369338437662765,33372772613751705814104385795744027595765805,1,[770047,131071,31231,8191,5503,823,607,127])
private def e100 : Entry := (524288,58970102976104238058381481496153733165,22721873905548675062897908979183412176271405,1,[524287,131071,31231,8191,5503,823,607,127,47])
private def e101 : Entry := (262112,720798367287300296722428976054835,86666985433056473148003273275679588915,1,[262111,31231,5503,823,607,127,47])
private def e102 : Entry := (131072,195138398679054096158239289722835,43338617790539675908229479234051983315,1,[131071,31231,8191,5503,823,607,127,47])
private def e103 : Entry := (58272,16650674095569853490521171725,616928770567253679482267771332365,0,[58271,8191,5503,823,127,61,47])
private def e104 : Entry := (31232,4011446646888325706381178925,330649936221892530828554594334765,1,[31231,8191,5503,823,607,127,47])
private def e105 : Entry := (1048574,2593332987638937016528640466700665,4365097034359443866715512263344793274745,0,[1048573,6143,5503,823,607,127,61,47])
private def e106 : Entry := (8192,467427050616920406218195,10587234997979332420625487315,1,[8191,5503,823,607,127,61,47])
private def e107 : Entry := (183488,2339721406739675128611153765811605,228432598615956053716925166758562186645,0,[183487,131071,8191,4937,607,127,43])
private def e108 : Entry := (131072,19536285221070465748948483755,1244952495904102490731905621425835,0,[131071,8191,4937,607,127,61,43,47])
private def e109 : Entry := (4938,168593642096404422315,1159602762818020597784235,0,[4937,607,127,61,43,47])
private def e110 : Entry := (8192,434471196786565329325,1923902416496335166386605,1,[8191,823,607,127,61,43,47])
private def e111 : Entry := (5504,214840321861195778605,1292544866069995412113965,1,[5503,823,607,127,61,47])
private def e112 : Entry := (7995392,3545332099799200151291452507709999396886875132745,65600191848654113756801463510858225452088057957450175305,0,[7995391,524287,210943,131071,19423,16381,761,43,47])
private def e113 : Entry := (155384,4511664183109107346657200689946037905,11527488488966867155714181431792008952286865,0,[155383,131071,16381,761,61,43,47,103])
private def e114 : Entry := (131072,506482279689829165438983734572215,74187578364215307695913847922823017655,0,[131071,19423,16381,761,61,43,47,103])
private def e115 : Entry := (16382,1921526353082796536516055,29141256395869673026003160535,0,[16381,761,607,61,43,47,103])
private def e116 : Entry := (5504,80504326450684431075,1195172105807128200022755,0,[5503,761,607,61,47,103])
private def e117 : Entry := (1032,174374656495074915,294242189981464936035,0,[1031,607,127,61,47,103])
private def e118 : Entry := (824,81707914778783315,234880041081227587155,1,[823,607,127,61,43,47])
private def e119 : Entry := (1524,393567141708610815,434656503726257126655,0,[1523,607,61,43,47,103])
private def e120 : Entry := (15608,360615362265956895027901030000357725,10781243833465722117001516958789482705245,0,[15607,13183,8191,5503,2251,127,19])
private def e121 : Entry := (8192,173655594141941385705,1784443262747012683155945,0,[8191,823,563,127,61,43,19])
private def e122 : Entry := (500954,14422036261600192015032096860717623297384859025,3844335708124850598824597397720607918196130322269585,0,[500953,131071,16381,15583,6091,43,47])
private def e123 : Entry := (6092,714686674781126035725,2124100454965008008513805,0,[6091,487,43,19,47,103])
private def e124 : Entry := (26162,1381242459360998480442405,50586715353469697540543771685,0,[26161,8191,1031,487,19,47])
private def e125 : Entry := (1032,44284608434951115,236072399540318655435,0,[1031,487,127,19,47,103])
private def e126 : Entry := (488,264785666468125,228974199360153885,1,[487,127,43,19,47,103])
private def e127 : Entry := (608,445513181328325,285394946635756485,1,[607,127,61,43,47,103])
private def e128 : Entry := (824,770822708076685,386952291731841165,1,[823,127,61,43,19,47])
private def e129 : Entry := (564,379246425879585,264707339301368865,0,[563,127,61,43,19,103])
private def e130 : Entry := (15584,87590906568686625555,26004545532812070943122195,0,[15583,8191,113,43,47,103])
private def e131 : Entry := (114,936414502485,418342811164245,0,[113,61,43,47,103])
private def e132 : Entry := (4,299143,2396295,1,[5,11,47,103])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 [e0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 [e3]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, by simp⟩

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
  apply exclude e7 []
  · decide +kernel
  · simp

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
  apply exclude e13 [e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e8,e12,e13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, b12, b13, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 [e17,e18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b17, b18, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 []
  · decide +kernel
  · simp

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
  apply exclude e26 [e25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b25, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 [e23,e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, b24, by simp⟩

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
  apply exclude e32 [e29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b29, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 [e30,e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b30, b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 [e34,e35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b34, b35, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 [e37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 [e38,e39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b38, b39, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 [e40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b40, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 [e41,e42,e43]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b41, b42, b43, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 [e36]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b36, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 [e32,e33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b32, b33, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 [e48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b48, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 [e26,e27]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, b27, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 [e49]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b49, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 [e28,e44,e45,e46,e47]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b28, b44, b45, b46, b47, by simp⟩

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
  apply exclude e56 [e55]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b55, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b59 : excluded e59 := by
  apply exclude e59 [e56]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b56, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 [e57,e58,e59,e60]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b57, b58, b59, b60, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 [e64]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b64, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b68 : excluded e68 := by
  apply exclude e68 [e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b69 : excluded e69 := by
  apply exclude e69 [e50,e51,e52,e53]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b50, b51, b52, b53, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b70 : excluded e70 := by
  apply exclude e70 [e65,e66]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b65, b66, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 [e54,e61,e62]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b54, b61, b62, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 [e63,e67,e68,e69,e70,e71]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b63, b67, b68, b69, b70, b71, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 [e19,e20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b19, b20, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 [e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b16, by simp⟩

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
  apply exclude e78 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 [e76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b76, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b81 : excluded e81 := by
  apply exclude e81 [e80]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b80, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 [e77,e78,e79]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b77, b78, b79, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b83 : excluded e83 := by
  apply exclude e83 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b84 : excluded e84 := by
  apply exclude e84 [e14]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b85 : excluded e85 := by
  apply exclude e85 [e72,e73,e74,e75]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b72, b73, b74, b75, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b86 : excluded e86 := by
  apply exclude e86 [e7,e15,e81,e82,e83,e84,e85]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b7, b15, b81, b82, b83, b84, b85, by simp⟩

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
  apply exclude e90 [e88]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b88, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b91 : excluded e91 := by
  apply exclude e91 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b92 : excluded e92 := by
  apply exclude e92 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b93 : excluded e93 := by
  apply exclude e93 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b94 : excluded e94 := by
  apply exclude e94 [e92]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b92, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b95 : excluded e95 := by
  apply exclude e95 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b96 : excluded e96 := by
  apply exclude e96 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b97 : excluded e97 := by
  apply exclude e97 [e89,e90]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b89, b90, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b98 : excluded e98 := by
  apply exclude e98 [e93,e94]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b93, b94, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b99 : excluded e99 := by
  apply exclude e99 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b100 : excluded e100 := by
  apply exclude e100 [e91,e95,e96,e97,e98]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b91, b95, b96, b97, b98, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b101 : excluded e101 := by
  apply exclude e101 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b102 : excluded e102 := by
  apply exclude e102 [e99,e100]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b99, b100, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b103 : excluded e103 := by
  apply exclude e103 []
  · decide +kernel
  · simp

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
  apply exclude e105 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b106 : excluded e106 := by
  apply exclude e106 [e87,e103,e104]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b87, b103, b104, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b107 : excluded e107 := by
  apply exclude e107 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b108 : excluded e108 := by
  apply exclude e108 [e107]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b107, by simp⟩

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
  apply exclude e110 [e6]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b6, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b111 : excluded e111 := by
  apply exclude e111 [e105,e106]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b105, b106, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b112 : excluded e112 := by
  apply exclude e112 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b113 : excluded e113 := by
  apply exclude e113 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b114 : excluded e114 := by
  apply exclude e114 [e112,e113]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b112, b113, by simp⟩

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
  apply exclude e117 [e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b118 : excluded e118 := by
  apply exclude e118 [e86,e109,e110,e111]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b86, b109, b110, b111, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b119 : excluded e119 := by
  apply exclude e119 [e2,e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, b4, by simp⟩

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
  apply exclude e122 []
  · decide +kernel
  · simp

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
  apply exclude e124 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b125 : excluded e125 := by
  apply exclude e125 [e124]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b124, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b126 : excluded e126 := by
  apply exclude e126 [e123,e125]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b123, b125, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b127 : excluded e127 := by
  apply exclude e127 [e115,e116,e117,e118,e119]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b115, b116, b117, b118, b119, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b128 : excluded e128 := by
  apply exclude e128 [e1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b129 : excluded e129 := by
  apply exclude e129 [e121,e120]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b121, b120, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b130 : excluded e130 := by
  apply exclude e130 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b131 : excluded e131 := by
  apply exclude e131 [e130]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b130, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e132 := by
  apply exclude e132 [e126,e127,e128,e129,e131]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b126, b127, b128, b129, b131, by simp⟩

private def baseSet : Finset ℕ := {13,47,103}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 11 baseSet))
    (odd : Odd a)
    (balance : (2^a + 1)*2097152*(∏ p ∈ X, (p+1)) = 2^a*2396295*(∏ p ∈ X, p)) :
    State 1 [5,11,47,103] 4 299143 2396295 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [5,11,47,103] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*798765 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*798765*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*798765*(∏ q ∈ X,q)) = 2^a*2396295*(∏ q ∈ X,q) by ring, ← balance]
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
    have value : Nat.factorization (2^a*798765) c = if c = 3 then 1 else if c ∈ [5,11,47,103] then 1 else 0 := by
      rw [show (798765:ℕ) = 103*11*5*47*3 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 103).factorization,(by norm_num : Nat.Prime 11).factorization,
        (by norm_num : Nat.Prime 5).factorization,(by norm_num : Nat.Prime 47).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [5,11,47,103] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*2097152*(∏ p ∈ X, A p) = 2^a*2396295 := by
    have h : ((2:ℚ)^a + 1)*2097152*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*2396295*(∏ p ∈ X,(p:ℚ)) := by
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
      if c ∈ X ∨ c ∈ [5,11,47,103] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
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
        rcases h with rfl|rfl|rfl|rfl <;> norm_num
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
    have eq : (2:ℚ)^a * (2097152 * ∏ p ∈ X, A p) < 2^a*2396295 := by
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

end ThreePrimes

open ThreePrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h103 h751 h151 h383 h1213
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h13 := f 103 13 h103 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h13,h47,h103]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*2097152*(∏ p ∈ X, (p+1)) =
      2^(e+13)*2396295*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet,prod_insert] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 11 baseSet) := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    refine ⟨pr,by omega,?_⟩
    simp [miss,show p ≠ 11 by omega,show p ≠ 5 by omega]
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₁ : p ≠ 37 := fun e => h37 (e ▸ mem)
  have absent₂ : p ≠ 751 := fun e => h751 (e ▸ mem)
  have absent₃ : p ≠ 151 := fun e => h151 (e ▸ mem)
  have absent₄ : p ≠ 383 := fun e => h383 (e ▸ mem)
  have absent₅ : p ≠ 1213 := fun e => h1213 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
