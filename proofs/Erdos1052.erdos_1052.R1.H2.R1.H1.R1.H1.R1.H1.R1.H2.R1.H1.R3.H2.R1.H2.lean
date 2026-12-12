import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1

/-!
# The prime exponent case a ≡ 5 (mod 6)

Following @muhuuh's valuation argument, one sees that the shifts in P
carry four factors of three. A prime q ≡ 2 (mod 3) dividing (2^a+1)/3
necessarily belongs to P but cannot divide any shift. Removing it leaves
at most three factors of three and changes the product by at most 1/2^81
in relative terms. We rule out the entire residual interval around 243/128.

We use @adammcarter's path bound. A root p accounts for its entire path. If every possible successor q has
q+1 ≥ k*p, this path costs at most (k+2)/(k*(p+1)) in reciprocal deficit.
For each non-dyadic shift allow 2/u against a divisor it consumes. Shifts
above u use at most that allowance or come from a geometric series of total
cost at most 4/u. We sort the small shifts and discard the high end until
the accumulated cost could cover the deficit. The certificate checks the
surviving branches, with u chosen so six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace PrimeExponentFive

private def M : ℕ := 10^23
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
  cond (Nat.ble 548 p) true (!([23,137,547].contains p)) &&
  screen 297456308545154579765307902190236351208657166016952834427209586122133929296816051885456203723238059429998818842428148751948829092421108071676832996496274815841688787046211974103995775379885781590967890737798017657459759414351624417931550494255171083338708022181761467861259630939509094577466327255927774296529941947813286931465553225484182443873245994365774538053404709413437153717685042271487379384584338189057079633533302584265852661214036658220928944172247953414695482770396810748619164210578224430315325561424370930622778221984313678098846350604217466652552903798942249218814591369832675250072433789440509515626109373613536722796322501084317807623534544080474874471456395633579848090253742545790187417917594637657899621409412775409622080792891436317132862905225804408917826407774039664065178101303643652537565565617829820421421778370662018251604401046837569419622177875797444315527542400108501590479785465199175662378623066694040773484459432347931849571157330551128384830671774949280822860235522862638901471053657501724516704113729491107902907890328266192848996837200614891492175825394954032013502174889700446713870247619644053887944169607793682516132618947452886770986088958609791918857171001475952447429081164786304735726798039664930160663401672787189386305147779878629852177133257435095272320522392724093912227629481593247671769565376087657253944271341027124755190029301638673247732995695699718147642224651045680264495195644440006058225957782405751814030566525901281497860124008794979258400444804339402463365616904842574749167460207354098428949569608521159229398323820761395404157874711073849127143497200576426110037187572657448058891835792005073092887010235261731400729832496034112077591586683693566527783272376246213896049114153674550515575660404667731923285666620331171010124074489773776174966346931123332591918246326148105295315520689627455620738604206247254750897170978287123599538891118385812912026547572267778532335680194654633452541587349938116146826988597090551693490228568113921850665783493699795867239058396265586532144226671944543676937358830390017685923907927094883701868250477185344979690978042629291071984135093946875739639852051640018504215882632844415545694980352057125228181021000436952975179189335421631864836594260977462582587237007430863956201474138541613639503765386100576202508615581069800141675009887847025501577709401366419783366215885810928699125021150175415258123884492653630586769892125708462240590706555591871530656268976729807965807649893237338719444777082242159011694942120586808958843764886717404999113912451963580848401882393983004353233145393777945506477239070479422448890919681225083178636814704078285730284577923622914245325126867647605120842629197079009659912886839696449796734065792381529569802485911103575835890915334100616713802472768464385064213765139491861989476030664823977364588481436214573369740943856654616875837214223715779458070948517189665738944229093273052905699454459804941447046500283236387938156627032621968186842589201655353267805451447329795605927901441464011428712434014267231855476249514815555263229520042205291195667651872191657579311230170576082432610372013022901892710379110827318829707099923715920907343317532132979113939168067123694564208886865164056576438676348526114735760447043447328451279819864683892189815793663440772468254058858628468667368036286865040853117009894121055156041302977358815436137517143209413435474502732890798355823686767526791380286140065931778217493126711438477716229208031063039096707149023304351160526401695202831889610620124357537522311626820632302293494834023231829782719777889731932611491141525735225729271317756191416836235212563642478951904878024390820718322603090318791535125826704230910267360231088751065358113656806981585489680712326653713126918154195160538121048797442370709226291145836169110172666553436958275808072790626281389808174645860676763453205863691451468268929235464857830242737581200537115924675755897539297307484388824290589992432724766011512170528054089985759741260948572567087360606730154967341900051214625706088437742429062935883091075098032494550096143867988886812519336284814266138715098357656106529612503720728459649068265972416420961606085740330086190880015148651164701753050410840171944614984921154648409259027404297892586239114328951204729430452015169633346436859649974481359144330236370001115637296026425805957770484227753356478257491030212506824879931825065562902330040506315557497548556565591737143687878067764862563296447294695251469646256176115573776679339191542070889474551507695029240425484465377402353221351209813481683231855826325404331210985157534483864454975775351657950749521840213374890513284971608293604313951682298540625240850335791314182297818786831429803517897160972167052913069920089887136660398271758369598005260374516312300092088249896712726161786454112732028887815173758000193066958890472103109908138197671215147408519687026928609611938286744177428442071188130141877025005530563885144202776803052468699770844261800903473983320224823316887102553109757786176418451601251170423443266953495165792906250795137897010661914467073703510693995291498933750456657006423547627617104856457087409546884603885857420996315744926215796806619520479006446574965218842744097084070904511851607031644583736600103790787160872318184025025627870351529233833278037138531416163950517801547063365721465456405901131368078374157029278915866714806043228688518450642351898607525876672256247398947087236647220175707017866689483776578031708741276928134887400769717867917358711395267369382072561407233858372339477444753220773144017246038962070145378615795920282328859268725882568353619580446537681633874222290224104395452647788579862744644755494727411993885043553278276854281119854034630260535889140393209296050474212656218741756388945553270878263018891875300909746521349235365387180112946633293442518744065321487653918137611573356411211338518703908558580568587202564191157786511534775851469366744557441117874409375686209881192167134416430354465884214057623135875835452154182380691315567653922626871743010379088814815953765885630637784464008364112311268140272601419593786005342935131460528852538479742054244218962648415495964941729028572853001661892747889677178635262645180317290222036032078361263980382328970499255752981459467019875160288502968594326280154651046155502580565817008064765367156574400448736741178436956733249774959752008053456380540030728165652007713275367935992410103527976315515654175908569897035574736971375749684246382560155372060101906778010848794827131118007407091383131765452735147018479194977547059621085517476984977349318400311320285221244605876022078124734870542125509159398189003122980712389546726314870601247854791803060313663139255152779846878246396197743393444265500833950977614603342104674158167300268341209797640598180058542937220433026243938471556783598558171725639635177728687021432533381819852411865206702730567405406943583792717375532764293624667276023592016559809476225534581519017857434690435317221264213016934102692611395080816823833492425097123123488800426003012586709639985705593574908955841916588710237141830956740007987096756606207397600807621125950287389119529334314750964192841717330346620550214878191657401941951182259013704086846171387245335782044732568914843684845742170259 p &&
  screen 24151934574502738425315919954553262520173769270785378136330536271234135918968518862919992001825580042545484744731395126580208759666521233567442118233552781092087322109037364721432236947369157875305336266351556463215256823828930687967631641099876379586282436381441217621754948763463988870772342220773704781913216449613345271688621840757352822205473967907682194036511735529727687452683245282182068556087776154785827394113832353009881846703855062028370967840384187449848421021559052097159544228881970177605 p &&
  screen 86260471238374250785508821944474265 p &&
  screen 123371889007895563711 p &&
  screen 23651 p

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

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({23,137,547} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([23,137,547] : List ℕ).contains p = false := by simpa using out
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
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({23,137,547} : Finset ℕ))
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
    (out : p ∉ ({23,137,547} : Finset ℕ))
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
    (out : ∀ p ∈ P, p ∉ ({23,137,547} : Finset ℕ)) :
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
    (out : ∀ p ∈ P, p ∉ ({23,137,547} : Finset ℕ))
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
    (∀ p ∈ X, p ∉ ({23,137,547} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({23,137,547} : Finset ℕ))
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
    have miss : ∀ q ∈ P.erase p, q ∉ ({23,137,547} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 38 s out pass

-- Certificates for disjoint subtrees of the increasing-prime search.
private def entry0 : Entry := (4194272,248738052219605910711323064743957905097443721175,532788987152136775005833834807532218341774312153235415,0,[4194271,524287,26161,16381,751,607,61,43])
private def entry1 : Entry := (16382,3424497254319546670897616985,70659198804800909008268349331545,0,[16381,751,607,127,103,61,43])
private def entry2 : Entry := (19424,4861375670081974744232847315,83780820364180944732775541729235,0,[19423,8191,751,127,103,61,43])
private def entry3 : Entry := (8192,472346619251291279860365,4313485062255107075774882445,0,[8191,751,607,127,103,61,43])
private def entry4 : Entry := (752,121943282781764599155,526612753296924316417395,0,[751,607,127,103,61,43])
private def entry5 : Entry := (608,1094625886523694525,701215383884053683645,0,[607,127,103,61,47,43])
private def entry6 : Entry := (192,517199622722132805,294886154689865423685,0,[191,127,103,73,61,11])
private def entry7 : Entry := (752,762446775795643575,893365084721326912695,0,[751,127,103,73,31,11])
private def entry8 : Entry := (74,1773029730465,90938564061345,0,[73,47,31,13,11])
private def entry9 : Entry := (253952,202312589122046824596112005016893945,50759493045421607893234079099274548787705,1,[253951,52321,16381,73,43])
private def entry10 : Entry := (52322,1583731068365699087733905581575,199879083151559190132088785235240455,1,[52321,16381,73,43,31])
private def entry11 : Entry := (2373248,192288410580869179679343795351909832761650715105,463006874471828029735280962701076576369347425400265185,1,[2373247,1048573,131071,16381,103,43,31])
private def entry12 : Entry := (786432,75907948751882943081085955827267078788405,146320929849550337400710365712044194061190501685,0,[786431,524287,131071,18541,16381,103,43,31])
private def entry13 : Entry := (524288,333105556491114669077155456316795595,186056920250537348350599563994863114578635,1,[524287,131071,18541,16381,103,43,31])
private def entry14 : Entry := (26162,103283072493596872745683815,3820245850644276488065762986855,1,[26161,16381,73,43,31])
private def entry15 : Entry := (18542,30668115261075948996455115,2707510351928272251260552407755,1,[18541,16381,103,43,31])
private def entry16 : Entry := (25112,93277074449745564355042065,3666916155939315274332761529105,1,[25111,16381,127,103,31])
private def entry17 : Entry := (253952,1111381280177959983729909642991275555,129176608590574797075144584936293559733795,0,[253951,131071,33023,13183,8191,127,73])
private def entry18 : Entry := (1048448,21082780817427218676784311822628371334347819555,60272820618501973365439587948603672568247248592243235,0,[1048447,524287,253951,131071,28031,13183,127,43])
private def entry19 : Entry := (253952,352075826446772486843614719580485795,109649320637204437416751290323388086270115,0,[253951,131071,28031,13183,8191,127,43])
private def entry20 : Entry := (131072,1160559195389798041732669780005,386795519347080961161213645117206565,1,[131071,25111,13183,8191,127,31])
private def entry21 : Entry := (33024,78279147862689539649318435,3880854299734792517803494223395,0,[33023,13183,8191,127,73,31])
private def entry22 : Entry := (28032,48681641897904932369488035,3294195768884291828923772721315,0,[28031,13183,8191,127,43,31])
private def entry23 : Entry := (25112,31368998184529320739459035,2951038134652829086229704855515,1,[25111,13183,8191,127,31])
private def entry24 : Entry := (85304,168687133503371540224602435,8108495421136027994328571113795,1,[85303,8191,127,103,73])
private def entry25 : Entry := (131072,202595571403277962673038275,11552280052202264162096909034435,0,[131071,9887,8191,127,73,43,31])
private def entry26 : Entry := (524222,8889228728443166689856304755112937545,1499992837098994113410506780393207228270665,1,[524221,131071,9343,127,103,43,31])
private def entry27 : Entry := (699008,1240705563911147827048875182895564479851732732905,516023087174853040512412048750262221375723514468830185,1,[699007,524287,507901,131071,9343,8191,103])
private def entry28 : Entry := (566912,48537706943184080876364024426187721845224460035,215977580207374418629372474702736888472277204600311555,1,[566911,524287,262111,253951,131071,9343,127])
private def entry29 : Entry := (699008,148617787740062034313341231901436418100925252355,266302542035727248620791915176343384059122281903244035,1,[699007,524287,262111,253951,131071,9343,103])
private def entry30 : Entry := (16777184,71982929119942854861756310636348248676426755505770135,3350635946890350466151975589951259701038956613962049242648215,1,[16777183,524221,253951,131071,9343,127,103,43])
private def entry31 : Entry := (67108352,63520316765142485866425708575504074459326918077687415,12985223303838268604240761108453348214113374708418159844763255,1,[67108351,524287,507901,262111,9343,127,103,43])
private def entry32 : Entry := (54001664,13323320163071902180512161775052264978712325078562935,10449126560025603783196668805678210771118520030341987259037815,1,[54001663,524287,507901,262111,131071,9343,127,43])
private def entry33 : Entry := (524222,3782934546207895156250642809771073767539849435,193472026391439901741358120103787391462380503085725915,1,[524221,507901,131071,9343,127,103,43])
private def entry34 : Entry := (524288,757631425606210282196108947093391898738045,380972639810083802623996490988421266252158107005,1,[524287,262111,253951,131071,9343,127,103,43])
private def entry35 : Entry := (524222,757444576946604953811881524777233487157175,380924680974126654094711607387635368826563647415,1,[524221,253951,131071,9343,127,103,43])
private def entry36 : Entry := (262112,2831040297050430064051853275127448195,726649029653765595225509102816627660522115,1,[262111,253951,131071,9343,127,103,43])
private def entry37 : Entry := (507902,8085449849617497008102005960098839145,1408051431684199440621077706886273393359465,1,[507901,131071,9343,8191,127,103,43])
private def entry38 : Entry := (1048574,35224922273567129155451804974561237042777244265,321493597775126132308247729207482762473048008587952745,1,[1048573,253951,210943,131071,9343,8191,127,43])
private def entry39 : Entry := (1048448,35183847371551885712969528769774938951618930595,321454966041026869889063905845751969454277160922523555,1,[1048447,524287,253951,210943,131071,9343,127,43])
private def entry40 : Entry := (524288,325991285835265416526001625288080088558045,306601064279860469712883823260262053736886233565,1,[524287,253951,210943,131071,9343,8191,127,43])
private def entry41 : Entry := (262112,1867002231200210591662768843813517955,603587015850515555968098438972273740184195,1,[262111,210943,131071,9343,127,43,31])
private def entry42 : Entry := (253952,1737189334904892485659086227710481955,584796236183350854995229374865793074664995,1,[253951,210943,131071,9343,8191,127,43])
private def entry43 : Entry := (253952,1430206458567925638689884093546402155,544986079166559976522222478106607946207595,0,[253951,196583,131071,9343,127,103,43])
private def entry44 : Entry := (253952,21377637627922482379470900707805,2772295056879587637396023451196735965,1,[253951,131071,9343,8191,127,103,43])
private def entry45 : Entry := (210944,15908443173445846323980712757725,2302791625878027080008463738539297245,1,[210943,131071,9343,8191,127,43,31])
private def entry46 : Entry := (262112,22415319611472736988213458689405,2861374948922294439578930985964330365,1,[262111,131071,9343,127,103,43,31])
private def entry47 : Entry := (131064,127154064594922941450309435,10915987131874493720828011630395,0,[131063,9343,8191,103,31])
private def entry48 : Entry := (210944,255412926114385439331366435,17569039878218881980060148610595,1,[210943,9343,8191,127,43,31])
private def entry49 : Entry := (63488,18651049747161327068608035,5287711062933978184950809720355,1,[63487,9343,8191,127,103,43])
private def entry50 : Entry := (131072,127166909748805711855705635,10916653436606225757709256711715,1,[131071,9343,8191,127,103,43,31])
private def entry51 : Entry := (16382,9529521946525055610135,146028280671391632126668055,1,[16381,127,103,73,43,31])
private def entry52 : Entry := (13184,5928987573073839599325,117519737750500939278790365,1,[13183,8191,127,73,43,31])
private def entry53 : Entry := (9888,2218117874857702022205,88137574690070756781415485,0,[9887,8191,127,73,43,31])
private def entry54 : Entry := (10664,3091793507690142179925,95055219876628348291719765,1,[10663,8191,127,103,73])
private def entry55 : Entry := (9344,1605644235346300674525,83288091466504610155635165,1,[9343,8191,127,103,43,31])
private def entry56 : Entry := (25112,19358372815890007384485,223851789020164536617591205,1,[25111,8191,127,103,31])
private def entry57 : Entry := (13184,859885053187721926365,88136216457249086801319645,0,[13183,6143,127,73,43,31])
private def entry58 : Entry := (7874,1039919117768175645,8568403048884417703965,1,[7873,103,73,43])
private def entry59 : Entry := (6278,608539675048049745,6831432228864154696785,1,[6277,127,103,31])
private def entry60 : Entry := (8192,1125870660866546595,8914491219790710709155,1,[8191,127,103,73,43,31])
private def entry61 : Entry := (5504,399336862601071395,5989066680809215118115,1,[5503,127,103,73,31])
private def entry62 : Entry := (3062,6717026083697989995560625,10577913688737803536984800945,0,[3061,823,61,43,37])
private def entry63 : Entry := (192,293681712669345,1367717037176595105,0,[191,103,61,43,37])
private def entry64 : Entry := (131072,5921221208853931521163094763636345,1518310255781503086397089485095775635065,1,[131071,15607,8191,5503,1663,73])
private def entry65 : Entry := (16382,176983007892682343851241948205,12158357040315878593403238274483245,1,[16381,5503,1951,1663,73])
private def entry66 : Entry := (4128,9316500019335929154735,67956736184437618903239855,0,[4127,1951,1663,73])
private def entry67 : Entry := (6278,22745081586383850178485,103359445851639189206599605,1,[6277,1951,1663])
private def entry68 : Entry := (128,63828945730935,8829363275627895,1,[127,61,43,37,13])
private def entry69 : Entry := (74,7571285377425,5075145819849105,1,[73,61,43,13])
private def entry70 : Entry := (1202744,2146314946723027924103483837209343471384073043567144165788065235,3816204007587765413667405924242414152215389304519906314133017450749395,0,[1202743,524287,253951,131071,16381,6007,1663,43])
private def entry71 : Entry := (4194272,2722439103545168110700190402314814767400980592472489169714115,11010394542315833576267262828330941934566305740899154978756355357635,0,[4194271,1048573,262111,63463,1663,751,127,43,37])
private def entry72 : Entry := (63464,2055843126668945472808884669750015,138991030134831890785988775151302843135,0,[63463,8191,1663,751,127,43,37])
private def entry73 : Entry := (5504,16315587610438745984355,46755112657253029152558435,0,[5503,1663,751,127,37,31])
private def entry74 : Entry := (8192,5372073247711982236425,46744169142890302388810505,0,[8191,1117,751,127,37,31])
private def entry75 : Entry := (3182,13281164385505794855,16251783000856132344615,0,[3181,751,127,31,13])
private def entry76 : Entry := (1664,4507972900005700125,8496295231192627503645,0,[1663,751,127,43,37,31])
private def entry77 : Entry := (5504,25297316173018935045,120446067691748177063685,0,[5503,3967,103,47,37])
private def entry78 : Entry := (3968,8572794813818235,21887346482236630395,0,[3967,103,47,43,37])
private def entry79 : Entry := (128,16731905669325,6802952032041165,0,[127,47,43,37,31,13])
private def entry80 : Entry := (62,1041808525065,69522545477385,1,[61,43,37,13])
private def entry81 : Entry := (74,1464038664165,83199111800805,1,[73,43,31,13])
private def entry82 : Entry := (48,40794101145,1245733754265,0,[47,37,31,13,11])
private def entry83 : Entry := (62,60422997915,1616803383195,1,[61,37,13,11])
private def entry84 : Entry := (12,19827,93555,1,[11,7,5])
private def entry85 : Entry := (4,115,243,3,[])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block0 : excluded entry0 := by
  apply exclude entry0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block1 : excluded entry1 := by
  apply exclude entry1 [entry0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block0,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block2 : excluded entry2 := by
  apply exclude entry2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block3 : excluded entry3 := by
  apply exclude entry3 [entry1,entry2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block1,block2,by simp⟩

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
  apply exclude entry6 []
  · decide +kernel
  · simp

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
  apply exclude entry11 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block12 : excluded entry12 := by
  apply exclude entry12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block13 : excluded entry13 := by
  apply exclude entry13 [entry11,entry12]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block11,block12,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block14 : excluded entry14 := by
  apply exclude entry14 [entry10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block10,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block15 : excluded entry15 := by
  apply exclude entry15 [entry13]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block13,by simp⟩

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
  apply exclude entry19 [entry18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block18,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block20 : excluded entry20 := by
  apply exclude entry20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block21 : excluded entry21 := by
  apply exclude entry21 [entry17]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block17,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block22 : excluded entry22 := by
  apply exclude entry22 [entry19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block19,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block23 : excluded entry23 := by
  apply exclude entry23 [entry20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block20,by simp⟩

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
  apply exclude entry30 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block31 : excluded entry31 := by
  apply exclude entry31 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block32 : excluded entry32 := by
  apply exclude entry32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block33 : excluded entry33 := by
  apply exclude entry33 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block34 : excluded entry34 := by
  apply exclude entry34 [entry28,entry29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block28,block29,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block35 : excluded entry35 := by
  apply exclude entry35 [entry30]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block30,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block36 : excluded entry36 := by
  apply exclude entry36 [entry31,entry32,entry33,entry34,entry35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block31,block32,block33,block34,block35,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block37 : excluded entry37 := by
  apply exclude entry37 [entry27]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block27,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block38 : excluded entry38 := by
  apply exclude entry38 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block39 : excluded entry39 := by
  apply exclude entry39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block40 : excluded entry40 := by
  apply exclude entry40 [entry38,entry39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block38,block39,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block41 : excluded entry41 := by
  apply exclude entry41 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block42 : excluded entry42 := by
  apply exclude entry42 [entry40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block40,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block43 : excluded entry43 := by
  apply exclude entry43 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block44 : excluded entry44 := by
  apply exclude entry44 [entry36,entry37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block36,block37,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block45 : excluded entry45 := by
  apply exclude entry45 [entry41,entry42]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block41,block42,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block46 : excluded entry46 := by
  apply exclude entry46 [entry26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block26,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block47 : excluded entry47 := by
  apply exclude entry47 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block48 : excluded entry48 := by
  apply exclude entry48 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block49 : excluded entry49 := by
  apply exclude entry49 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block50 : excluded entry50 := by
  apply exclude entry50 [entry43,entry44,entry45,entry46]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block43,block44,block45,block46,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block51 : excluded entry51 := by
  apply exclude entry51 [entry14,entry15,entry16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block14,block15,block16,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block52 : excluded entry52 := by
  apply exclude entry52 [entry21,entry22,entry23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block21,block22,block23,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block53 : excluded entry53 := by
  apply exclude entry53 [entry25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block25,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block54 : excluded entry54 := by
  apply exclude entry54 [entry24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block24,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block55 : excluded entry55 := by
  apply exclude entry55 [entry47,entry48,entry49,entry50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block47,block48,block49,block50,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block56 : excluded entry56 := by
  apply exclude entry56 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block57 : excluded entry57 := by
  apply exclude entry57 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block58 : excluded entry58 := by
  apply exclude entry58 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block59 : excluded entry59 := by
  apply exclude entry59 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block60 : excluded entry60 := by
  apply exclude entry60 [entry51,entry52,entry53,entry54,entry55,entry56]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block51,block52,block53,block54,block55,block56,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block61 : excluded entry61 := by
  apply exclude entry61 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block62 : excluded entry62 := by
  apply exclude entry62 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block63 : excluded entry63 := by
  apply exclude entry63 []
  · decide +kernel
  · simp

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
  apply exclude entry67 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block68 : excluded entry68 := by
  apply exclude entry68 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block69 : excluded entry69 := by
  apply exclude entry69 [entry64,entry65,entry66,entry67]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block64,block65,block66,block67,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block70 : excluded entry70 := by
  apply exclude entry70 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block71 : excluded entry71 := by
  apply exclude entry71 []
  · decide +kernel
  · simp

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
  apply exclude entry74 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block75 : excluded entry75 := by
  apply exclude entry75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block76 : excluded entry76 := by
  apply exclude entry76 [entry72,entry70,entry73]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block72,block70,block73,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block77 : excluded entry77 := by
  apply exclude entry77 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block78 : excluded entry78 := by
  apply exclude entry78 [entry77]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block77,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block79 : excluded entry79 := by
  apply exclude entry79 [entry74,entry75,entry76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block74,block75,block76,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block80 : excluded entry80 := by
  apply exclude entry80 [entry62,entry63,entry68,entry69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block62,block63,block68,block69,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block81 : excluded entry81 := by
  apply exclude entry81 [entry57,entry58,entry59,entry60,entry61]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block57,block58,block59,block60,block61,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block82 : excluded entry82 := by
  apply exclude entry82 [entry8]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block8,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block83 : excluded entry83 := by
  apply exclude entry83 [entry6]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block6,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block84 : excluded entry84 := by
  apply exclude entry84 [entry5,entry78,entry79,entry80,entry81,entry82,entry83]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block5,block78,block79,block80,block81,block82,block83,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block85 : excluded entry85 := by
  apply exclude entry85 [entry84]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block84,by simp⟩

private lemma mod_nine {a : ℕ} (hmod : a % 6 = 5) : (2 ^ a + 1) % 9 = 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 5 := ⟨a / 6, by omega⟩
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma fac_three_of_mod_nine {N : ℕ} (h : N % 9 = 6) : N.factorization 3 = 1 := by
  have hne : N ≠ 0 := by omega
  have h1 : 3 ^ 1 ∣ N := by norm_num; omega
  have h2 : ¬ 3 ^ 2 ∣ N := by norm_num; omega
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hne] at h1 h2
  omega

private lemma two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pr := Nat.minFac_prime (by omega : n ≠ 1)
    have dv := Nat.minFac_dvd n
    by_cases eq : n.minFac % 3 = 2
    · exact ⟨_,pr,dv,eq⟩
    obtain ⟨m,hm⟩ := dv
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hm; omega)
    have lt : m < n := by
      have := Nat.mul_le_mul_right m pr.two_le
      omega
    have mod : m % 3 = 2 := by
      have key := Nat.mul_mod n.minFac m 3
      rw [← hm,h] at key
      have lo : n.minFac % 3 ≤ 1 := by omega
      interval_cases n.minFac % 3 <;> simp at key
      omega
    obtain ⟨q,pq,dq,rq⟩ := ih m lt mod
    exact ⟨q,pq,dvd_trans dq (by rw [hm]; exact dvd_mul_left ..),rq⟩

private lemma reserve {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (hmod : a % 6 = 5) :
    ∃ q ∈ P, q ∣ 2^a+1 ∧ (∑ p ∈ P.erase q, (p+1).factorization 3) ≤ 3 ∧
      ∀ r : ℕ, 3 < r → (∑ p ∈ P.erase q, (p+1).factorization r) ≤
        if r ∈ P.erase q then 1 else 0 := by
  have hPne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1ne : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hB : 2 ^ (a + 1) ≠ 0 := by positivity
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1ne
  have hprod : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hPne
  have hfacL : ∀ r, ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization r =
      (2 ^ a + 1).factorization r + (256 : ℕ).factorization r +
        ∑ p ∈ P, (p + 1).factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod1, Nat.factorization_mul hA (by norm_num),
      Nat.factorization_prod hP1ne]
    simp [Finset.sum_apply]
  have hfacR : ∀ r, (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization r =
      (2 ^ (a + 1)).factorization r + (243 : ℕ).factorization r +
        ∑ p ∈ P, p.factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod, Nat.factorization_mul hB (by norm_num),
      Nat.factorization_prod hPne]
    simp [Finset.sum_apply]
  -- valuations at 3
  have E3 : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization 3 =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization 3 := by rw [E]
  have v3A : (2 ^ a + 1).factorization 3 = 1 := fac_three_of_mod_nine (mod_nine hmod)
  have v3C : (256 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have v3B : (2 ^ (a + 1)).factorization 3 = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  have v3D : (243 : ℕ).factorization 3 = 5 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.factorization_pow, Nat.prime_three.factorization]
    simp
  have v3p : ∑ p ∈ P, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3
    have := (hP p hp).2.1
    omega
  rw [hfacL, hfacR, v3A, v3B, v3C, v3D, v3p] at E3
  have S3 : ∑ p ∈ P, (p + 1).factorization 3 = 4 := by omega
  have ord : ∀ r : ℕ, 3 < r → (2^a+1).factorization r + (∑ p ∈ P, (p+1).factorization r) ≤
      if r ∈ P then 1 else 0 := by
    intro r gt
    have ea : (2 ^ (a+1)).factorization r = 0 := by
      simp [Nat.factorization_pow,Nat.prime_two.factorization,show r ≠ 2 by omega]
    have eb : (243 : ℕ).factorization r = 0 := by
      rw [show (243 : ℕ) = 3^5 by decide,Nat.factorization_pow,Nat.prime_three.factorization]
      simp [show r ≠ 3 by omega]
    have ep : (∑ p ∈ P, p.factorization r) = if r ∈ P then 1 else 0 := by
      calc
        _ = ∑ p ∈ P, if p = r then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(hP p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have bal := hfacL r
    rw [E,hfacR,ea,eb,ep] at bal
    omega
  have mod := mod_nine hmod
  obtain ⟨q,pq,dq,mq⟩ := two_mod_three (show ((2^a+1)/3) % 3 = 2 by omega)
  have d : q ∣ 2^a+1 := dvd_trans dq (Nat.div_dvd_of_dvd (by omega))
  have gt : 3 < q := by
    have h := pq.two_le
    have ne : q ≠ 2 := by
      intro e
      have x := dvd_pow_self 2 (show a ≠ 0 by omega)
      rw [e] at d
      omega
    omega
  have pos := pq.factorization_pos_of_dvd hA d
  have mem : q ∈ P := by
    have := ord q gt
    split at this <;> omega
  refine ⟨q,mem,d,?_,?_⟩
  · rw [← add_sum_erase P _ mem] at S3
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1 ≠ 0) (by omega)
    omega
  · intro r hr
    have t := ord r hr
    rw [← add_sum_erase P _ mem] at t
    by_cases e : r = q
    · subst r
      rw [if_pos mem] at t
      simp only [notMem_erase,if_false]
      omega
    · simp only [mem_erase,and_iff_right e]
      omega

private lemma norms {a q : ℕ} (ha : 2^80 < a)
    (prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (mem : q ∈ P) (large : 2^81 ≤ q) :
    (1 - (115 : ℚ) / 243) * (∏ p ∈ P.erase q, A p) < 1 ∧
    1 ≤ (1 + 1 / (M : ℚ)) * (1 - (115 : ℚ) / 243) * (∏ p ∈ P.erase q, A p) := by
  have den : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos fun p h => by exact_mod_cast (prime p h).1.pos
  have factor : ∏ p ∈ P, A p = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0:ℚ) < p := by exact_mod_cast (prime _ hp).1.pos
    unfold A
    field_simp
  have ratio : (1 + 1 / (2:ℚ)^a) * (1 - (115 : ℚ) / 243) * (∏ p ∈ P, A p) = 1 := by
    have e := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at e
    rw [pow_succ] at e
    rw [factor]
    field_simp
    linarith
  let x := (1 - (115 : ℚ) / 243) * (∏ p ∈ P.erase q, A p)
  have xx : (1 + 1 / (2:ℚ)^a) * A q * x = 1 := by
    rw [← mul_prod_erase P A mem] at ratio
    unfold x
    refine Eq.trans ?_ ratio
    ac_rfl
  have pos : 0 < x := by
    refine mul_pos (by norm_num) (prod_pos (fun _ _ => ?_))
    unfold A
    positivity
  have up : 1 < (1 + 1 / (2:ℚ)^a) * A q := by
    have qq : 0 < q := by omega
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (show 0 < 1 / (2:ℚ)^a by positivity))
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have a0 : (4 * (M:ℚ)) ≤ (2:ℚ)^a := by
    exact_mod_cast (le_trans (by decide : 4*M ≤ 2^80) (Nat.pow_le_pow_right (by decide) (show 80 ≤ a by omega)))
  have q0 : (4 * (M:ℚ)) ≤ q := by exact_mod_cast le_trans (by decide : 4*M ≤ 2^81) large
  have hi : (1 + 1 / (2:ℚ)^a) * A q ≤ 1 + 1 / (M : ℚ) := by
    have m : 0 < M := by decide
    unfold A
    calc _ ≤ (1 + 1/(4*(M:ℚ))) * (1 + 1/(4*(M:ℚ))) := by gcongr
         _ ≤ _ := by norm_num [M]
  constructor
  · exact lt_of_lt_of_eq (by simpa using mul_lt_mul_of_pos_right up pos) xx
  · rw [mul_assoc]
    exact xx.ge.trans (mul_le_mul_of_nonneg_right hi pos.le)

private lemma startState {X : Finset ℕ}
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 3 < p)
    (ternary : (∑ p ∈ X, (p+1).factorization 3) ≤ 3)
    (ordinary : ∀ r, 3 < r → (∑ p ∈ X, (p+1).factorization r) ≤ if r ∈ X then 1 else 0)
    (small : (1 - (115 : ℚ) / 243) * (∏ p ∈ X, A p) < 1)
    (near : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (115 : ℚ) / 243) * (∏ p ∈ X, A p)) :
    State 3 [] 4 115 243 X := by
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (ordinary c gt).trans (by split <;> decide)
  constructor
  · exact le_rfl
  · exact ternary
  · simp
  · intro p hp
    obtain ⟨pp,gt⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := ordinary c (by omega)
      by_contra h
      rw [if_neg (by simpa using h)] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · intro h hh
    exact (prime h (by simpa using hh)).2
  · decide
  · exact small
  · exact near

end PrimeExponentFive

open PrimeExponentFive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro a P _ ha hP E floor hmod _ _ _ _
  obtain ⟨q,mem,dv,three,ordinary⟩ := reserve hP E hmod
  have large := floor q mem dv
  obtain ⟨small,near⟩ := norms ha hP E mem large
  have st := startState (fun p hp => ⟨(hP p (mem_of_mem_erase hp)).1,
    (hP p (mem_of_mem_erase hp)).2.1⟩) three ordinary small near
  exact block85 _ st (fun p hp => (hP p (mem_of_mem_erase hp)).2.2)
