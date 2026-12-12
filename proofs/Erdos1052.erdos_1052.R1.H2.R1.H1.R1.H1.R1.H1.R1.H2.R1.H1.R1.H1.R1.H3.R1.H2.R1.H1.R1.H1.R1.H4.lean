import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
# The 1663 branch without 6007 or 6143

We use the split of @PastaPastaPasta. Two further primes are forced by
successor divisibility. Removing the six specified primes leaves only
37, 43, 47 and 1663 as possible prime factors greater than three outside
the remaining set. At most one more factor of three can occur in the shifts.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace SixPrimes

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
  cond (Nat.ble 6144 p) true (!([2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007].contains p)) &&
  screen 3092858615110572297235686347065745778412919505737667189178709906798945357539426181763004985222161661360237841578592063421558014159861172970187212228118250243682336501193032406628558585569178594874182399941125524297176216838822286729590553389813421488261029164754113732993932654038594042557173815402819804263177638498833840572678663260609331832650665777365578731977608931350631235020978661812822473639210605560963196718895136400144613032812181020631069287491677601359746924205581796240727273171624761187883368023440169280488314539490578772502270595150609838707978270390557394659000204365255910922997987902775970822478909512683537539526532777661672512024677338515192708256151430123760319956513339575918329141510230856205364215723475533874447309107002144886067702720927883403713460523083855837241639565346373036932387762735124444599227923816984974616908365735088247177600338040459975120238735936831684426989871669119644360886211439190668935722205968466270557230082884172875379879165338469416976544682299340020953855516954731595190276927566435840660112698949159652538116658397983862232723968787213483999218531786258919139189681478758520323017855927298114233923740752603610058617513757866286927314322263333695613531560994485441485184027603236347639324311951454203190608797067615772196998063183629287911460919196063926369057551720004444862464001769297507451076398775299712121023619234993328534767771237808262131160570707202489415817121348451680023549838635862093544869328182590815620932688308272315473387009022349140336239456294789862518999950484557799133739181001482819839904526873029671884864205340449008325492477227732124334756396909471945577166893951533666269370585075106473654600737908497861082543831245805619821206631772331861631073785565269729467876530723409528115718761171634317691138171323106249267230543739537311034288060675409723022236456902343803416868448444682366920620745339268389707246254433199300769688427459324633236347312798685546643190674066376735513616338804340490414402851445513972801426159891973864664336961421348474487736149744471573914974043525616642165051960397028372858483385120487978608023321101678155376004480058491245507536675571314251064904146797643365273396137394234385301838011124443649415914486216228363206868001882178934938162445986454880814918358622079828872827288758534473336146187966074664523822060721444921743365939614346087655300907124126614865542745590207629857781737895754083700539027659032555443191716297676115932668785830427665883957823333302341416559331842877025410276765881322736529470667072944829879624086734435232942372539435656709799351216573353759136966954401203997677865355857439873205390569663423534581231697945157908768298770579050779860639528450392008120961464211055375936937458161484372759323428992882019754228459711430497940382189316568528139784126703862526304181805973889339180078451013621179280401679245725168729538118442825142009679506311974824394520804253838986410918619120640972462612306897079523004192567970000135820128118486430293735603551861912125638447985252359819593209507760817981635988591489059042522166926726687170274857517566720244958137995232209526016087888582232389815507507103162164244696772377093365044983800055766855652874153180593007746124299670316042699111676940113311135901498935455251026238118960720283206843921920123102587323890654562024486900065956548917322878282250388331303150136093119251186087972083678871940747482246322063570227087327082789686706847775995902203592415646977832095344696376308683323077102002089961981911022730117499899194737838515721445171763555115510820209065131050628183575868878558459090227521024397893314855759157016907848263588743523231976422652385341711228348928464654064251745435523836843325483383472690767782028113388930519131719971962374512455832254947699387032776227627453818684105755257084458445754128764129560616519945006274118754357555591683898311303832153335300281013163340498472741368773402779673973780399209326817935257204946915206756897508006917501774074971654160025673287199700596045295714493658147640202426667549004778990594940078377749203248333212783106652732106796388478027451939837293868966839496864236698939151991365916519737295237019090766695135009329291656852090712604950461196978395031529529057047844832844974707136643744833569748892654363782616246217227931401395424483753812644708790712871216691100962008660545348982002188853634671401194444894505697000152945496515772285647064617205762177563176920987015862881000684546179482934563451150649831958143862666598647252468723801554504977556419259089316969430690852025044947541033138673085200983592513660037415415010964203906469156681822681633226666799206709427511135985806711964543934726198938326241416569387410447308044408146947188401616545854141616542448615281006259519177618210446690315477972694381926738042694059061450840826536489335807275263248580061657274072406071507888551329500481717912116048767266435383576128696625278649351122631293629414285693565907217153781658183935150071646403042039605010120562258731292337753993197115240438120981677600849960310765534144625287117560858979821417780016950057135754198938546837894294188233702707965033679844069773310699356306736260745024892495443137549000656128770684201689069953041574234670650928639853190638493183879589126935066866742037007311047718500544820564596673181670028271133558427399523133655603178101761257891132529143450003638490394597232888802894178273633181052264353398969065257177814758328383142353407322893373367888772821219281816806168808782711428039954198863093969419602553046973818394979663916199449151880374115938326601686719133820909506333067848133813778990380551291594323634890099227044475392996920202266782976380867044451100445446764670638977426377813697126366905716200669311581658241394330375677400363728908986723139336204634365584021720322015341598547445880031434285553265682938300390043436341655515187182532824773771883615912142019490308885898947432535950777799619470397864927542914210511355520960333832389829211217661818015220156348852645106660537725276735924536083934688950630338867190846861543079017092239477577335771982463041456602876467800531969240182082984200588660017444662866745928106737632445068586587290536669124899047023826414712114647378380740590160168434405086594101791952874702564850311056157865918368961936454916779472226032551231748582632138185233258060560951309680430077066777328924131422851398058513797327417357243620355749320348730817597361273020081148356563498235035646115827068294803462395030638821933809609529680862579383943605197777987108568077603226513461561058815739848079344860221751731727249379108502853449222692990915930618956931110162317384371871734305530991625255956197486866651275844297707669510062128323111322634453275077528415924397468985105463121224431151282895927766829217735928519418564882697350809634212145864842604722299786760373140687863644903566047803547287314357866589793033229659424088896484682277983646447653824071179912718299571469467124941914932195066574048748817799927810594301299652727362049824651481709239956530899821615106638417810107488006492588932637816898178868303164733122684309206554467884810489749543395357218036062498895986911803230315734482547383766458511007600637606955398407121758005435921414968942931473559284944183829889385794675758205484495904492805 p &&
  screen 13942338591785103858909262253498015458663601785954240980976294093777455250184030168815794212523856915221607309599214973736663863463028714063543732686734848299657726158237664143668552897514412590454905773988755507685276768618035125120223978491269084054584543610738968867283329155641205 p &&
  screen 205637 p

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

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007] : List ℕ).contains p = false := by simpa using out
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
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ))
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
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ))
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ)) :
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ))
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
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ))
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
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,13,19,37,43,47,1663,6143,6007} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 38 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 38 s out pass
private def e0 : Entry := (1524,1306242912119187,6650308142771235219,0,[1523,991,37,43,47,1663])
private def e1 : Entry := (524288,10314825301753911306361231546546828922361,64369037586838449711871754329843433424402566649,0,[524287,131071,126943,16381,3547,127,43,47,1663])
private def e2 : Entry := (5504,5748202890938499061875,302631919618708441520003187,0,[5503,3967,3547,127,47,1663])
private def e3 : Entry := (3548,6274917955909491,13862865808956438387,0,[3547,127,31,43,47,1663])
private def e4 : Entry := (3182,2494347945764667,10666367354675455803,0,[3181,761,31,47,1663])
private def e5 : Entry := (9398,168928759236272728673861,1401631385264611880177339973,1,[9397,8191,5503,751,31,1663])
private def e6 : Entry := (16382,435977843886786020828287155,17355087666010989678284675780787,0,[16381,7103,5503,751,127,31,1663])
private def e7 : Entry := (8192,33846146464631344465,149157325238332646608209,1,[8191,5503,751,127,31,37,1663])
private def e8 : Entry := (33024,664104391275814884692891835,33366682268871258277022535686331,0,[33023,9397,8191,3967,751,1663])
private def e9 : Entry := (9012,44206975837617189145635,968902918623589969753394211,0,[9011,8191,3967,127,37,43,1663])
private def e10 : Entry := (2096894,2566425149425072238225444976612200730295648546442801285798763,4743128625937476657447476226969829525969980450607932331790051941227,0,[2096893,1523107,524287,131071,751,127,37,43,1663])
private def e11 : Entry := (6152192,1635565220649780686018748818041408812982181319347420746864785082059,20089215099734943152498525004704857417598656511504867127086059249034053323,0,[6152191,2096893,1048573,380777,131071,127,37,43,1663])
private def e12 : Entry := (699008,1185903327014806704043713840718858441997463004365,990132376261320100345640793963476166890239790273733837,0,[699007,524287,380777,131071,8191,751,37,1663])
private def e13 : Entry := (524288,3722972461360527848179695397714157921571507,1416484207255893146056678679846519658444392960691,0,[524287,380777,131071,8191,751,127,37,43,1663])
private def e14 : Entry := (1048448,937067508141893281615930006632898230403086329787,1124753014184853479611849062357240208299521893135460283,0,[1048447,524287,288383,131071,63463,127,37,43,1663])
private def e15 : Entry := (9392522,1036161584144252248400965821153857208123768925002843643964260847747,277452828834549828161549475129237980767393034463900865491435785906082254979,1,[9392521,6152191,1048573,262111,131071,127,43,1663])
private def e16 : Entry := (6758432,4049273433576530160313698173839846027741222360193296703665483,32450624314915994069481471804550117448488961479310448771787780502859,1,[6758431,4696261,1048573,262111,131071,751,43])
private def e17 : Entry := (98435054,1422500320543776521286853230887159441326495509719669237492295801886931406682294896114559315,233705778287432861232529793951727713399418954622665469161079343910974166858331770180646139446978899,1,[98435053,54493183,33554167,1048573,262111,63463,127,37,43])
private def e18 : Entry := (54493184,38570744095567334211270114373794764151657024457625600205348929824931299778215437887,2374212957323575182435567886083504352859127882246027430503637194272391633276529755925931583,1,[54493183,49217527,33554167,1048573,262111,63463,127,37,43])
private def e19 : Entry := (36612608,894586578883952474078408987026299168023036988919517109097368091944116056057,32410696222215759823100708021918835635190483765052442690426349031827029062655438841,1,[36612607,33554167,6152191,1048573,262111,63463,127,37])
private def e20 : Entry := (33554168,57659610526589926820015561790849139025278443179368904463449994693398653747,17170172214297447037456350847781650858463723129030367452222195667018763095904512819,1,[33554167,19396213,6152191,1048573,63463,127,43,1663])
private def e21 : Entry := (98435054,2416280649770106657735978349175565462933379228753763741530288329274933032786932237,2401005187581022024927163139282668136787685306634316737276923402404178474547856876967375373,1,[98435053,18785047,4194271,1048573,262111,127,43,1663])
private def e22 : Entry := (1073733344,13381141195634784970295908927702026558659329326578561175971108785144248847479536447,17855270420138324152024836645054876954469586741441869919948882713956287190519906761907567423,1,[1073733343,18785047,6152191,1048573,262111,127,43,1663])
private def e23 : Entry := (19396214,16968820673425720366739807290919426922801000415510828572352719231653,511715049111409829886593544336286186406109355330751243272473301662317025957,1,[19396213,6152191,4194271,1048573,63463,127,43,1663])
private def e24 : Entry := (18785048,15602849011306817732841964312841728567732591259054183151657451145255,495591136690710804768006228857855902958455102912504758025798375073103366183,1,[18785047,6152191,4194271,1048573,262111,127,43,1663])
private def e25 : Entry := (33554168,48612210452279527714014527387991354577373086706783557848055643780615,885233226418860580539941010535492204507329504425960235238816755983178937863,1,[33554167,6152191,1048573,262111,63463,127,37,43,1663])
private def e26 : Entry := (5457818,1498767353861284427595106239900487726550478509540308002529399,23404555876777637902729731713873921990870288035503289431305955303543,1,[5457817,4194271,1048573,262111,751,127,37,1663])
private def e27 : Entry := (6152192,2235025610257937506173188590461017718702298813181108603383153,26382214358617830701621679672020831406940589656895974656108040351089,1,[6152191,4194271,1048573,262111,63463,127,37,43,1663])
private def e28 : Entry := (4696262,691274716308021298633465852208156247112637139962136091738123,20138803295609146762288188224033392611508683739286369170669213892619,1,[4696261,4194271,1048573,262111,751,127,43,1663])
private def e29 : Entry := (90166184,457703233832703309837132996577245702866527891294706960137888806169545223465,129627481570223999345716011166805741957410014201953381591875329673739459094203280681,1,[90166183,67108351,6152191,3405823,1048573,63463,127,37])
private def e30 : Entry := (67108352,21020674385325204677272146486860099133452693101490452648669230289583,1437650760598615994931447981631935577858608190189811867625308367259368837807,1,[67108351,6152191,3405823,1048573,262111,63463,127,37,43])
private def e31 : Entry := (6152192,632462318131520092638548196221936732280146902017524396395345,21422829486580827994588154634166701218133167810811084713217113131857,1,[6152191,3405823,1048573,262111,131071,63463,127,37,43])
private def e32 : Entry := (6152192,2032554197773876544216790954177169561495687618160721071,6290059549947495214692059638497567612331341884417095284522159,1,[6152191,1048573,262111,131071,63463,127,37,43,1663])
private def e33 : Entry := (3405824,668803684360113412191339612634351237282901822993929391,3482146358359294760937713837910217874921823430191144051479727,1,[3405823,1048573,262111,131071,63463,751,127,37,43])
private def e34 : Entry := (4194272,1060319448015987174891459574466397060016389299773321871,4288263215270434663296649871894554542754051305769924024808079,1,[4194271,1048573,262111,63463,751,127,37,43,1663])
private def e35 : Entry := (4696262,1309590164915024359509637589554352996938016824313288021,4801502643870447751775740819807159006060572561784007082677589,1,[4696261,1048573,262111,131071,751,127,43,1663])
private def e36 : Entry := (6152192,24755786175879107228374199981711997633710979004137189,4717552160817376195253445543193731475951936135590007240031973,0,[6152191,786431,524287,262111,131071,63463,127,37,43,1663])
private def e37 : Entry := (2097024,1968004812082414783040041405644488768981380411035,2044699402471464176050301290686919144910357805334572699,0,[2097023,524287,262111,131071,63463,751,37,1663])
private def e38 : Entry := (786432,128663776265680154465346355057256456693410439451,766808468855628213632093922830700717183835179302789403,0,[786431,524287,262111,131071,63463,751,127,37,43,1663])
private def e39 : Entry := (1689608,1396219719965027559987109632270282425784477352003,1647448989978461453261991600880702498577533446413287491,1,[1689607,524287,262111,131071,63463,751,37,43])
private def e40 : Entry := (1048574,496565104681442229164282187071367829880331330385,1022409666726454886509872602865803030551447749983232849,1,[1048573,262111,131071,63463,751,127,37,43,1663])
private def e41 : Entry := (524222,1403032110464876770273502394600472294938095,974925885398619627744361461814317416824481732079,1,[524221,131071,63463,751,127,37,43,1663])
private def e42 : Entry := (524288,1403442898946990847322961723089437683343077,975048629638999751576545078755416199493452291813,1,[524287,262111,131071,63463,751,127,37,43,1663])
private def e43 : Entry := (262112,6224067910819349234232249832808915227,1859761217880664123994196077254282863190299,1,[262111,131071,63463,751,127,37,43,1663])
private def e44 : Entry := (288384,7559096215063451977998397129662237243,2046169444609648439286478809919544982604347,0,[288383,131071,63463,8191,127,37,43,1663])
private def e45 : Entry := (195072,2817387889636163791857001858499890107,1384091016909626193985265109003705347754939,0,[195071,131071,63463,8191,751,37,43,1663])
private def e46 : Entry := (524288,19546707249031205238709770908471847355,3719983631511076420205733749271935170570683,1,[524287,131071,63463,8191,751,127,37,43,1663])
private def e47 : Entry := (196584,2894221126390772628206515207801131843,1394819139580691369256349590268545341838147,0,[196583,131071,63463,751,127,37,43,1663])
private def e48 : Entry := (190754,2597965987317115540959383708841978853,1353453428487893768839403475338639809096677,1,[190753,131071,63463,8191,37,43,1663])
private def e49 : Entry := (262128,6224880960943736629325895476716864875,1859874742988294443309234008272958418683243,0,[262127,131071,63463,8191,751,37,1663])
private def e50 : Entry := (131072,50815632774212193352852744246853,7095319226894957189870688667222218309,1,[131071,63463,8191,751,127,37,43,1663])
private def e51 : Entry := (4194272,3210044312132928260029586120152467891264045,11989552077657087988130204171476808964594713467437,0,[4194271,524287,48767,8191,7933,751,37,43,1663])
private def e52 : Entry := (131072,13159080653761652472694537095309,5452270342372506456965852138008381581,0,[131071,48767,8191,7933,751,37,43,1663])
private def e53 : Entry := (1048448,19132429828315052274746671604575464811,17625610895296088803698034403146402619157867,1,[1048447,524287,37591,7933,751,43,1663])
private def e54 : Entry := (524288,34282663924323243252762983303189,16811160597813803467126172713686435861,1,[524287,37591,8191,7933,751,43,1663])
private def e55 : Entry := (66048,868029198872684831765456115,56337532876397038433842543224051,0,[66047,8191,7933,751,127,37,1663])
private def e56 : Entry := (79824,1226992102078725603113513091,68088344463679513057438086934659,0,[79823,8191,7933,751,127,37,43])
private def e57 : Entry := (63464,800697597400239321228044731,54133402712231974959149534734779,1,[63463,8191,751,127,37,43,1663])
private def e58 : Entry := (8192,26057121312865909650701,852991549599482768844043533,1,[8191,7933,751,127,37,43,1663])
private def e59 : Entry := (4194272,9755642807077217406044820366629961661361998426035,30246904895935076493126237993428946912371191604571434931,0,[4194271,524287,524221,7103,3967,751,127,43,1663])
private def e60 : Entry := (524222,33951077844199357160128360738452784467,13754834329465204497424767225449910510142803,0,[524221,131071,7103,3967,751,127,43,1663])
private def e61 : Entry := (131072,3984413005938748410088670810703,12707627025786142929400066114399162959,0,[131071,126943,8191,7103,751,127,43,1663])
private def e62 : Entry := (131072,819963112362966813998361489,100104984329865710826119330048913,0,[131071,8191,7103,3967,751,127,43,1663])
private def e63 : Entry := (7934,8765627300150117936205,739689778635713112818854989,0,[7933,7103,751,127,43,1663])
private def e64 : Entry := (7104,12857039630395296657,93242125127406165740433,0,[7103,3967,751,127,43,1663])
private def e65 : Entry := (8192,16836599744667235153,107524461061323934053201,1,[8191,3967,751,127,37,43,1663])
private def e66 : Entry := (1048574,44617786766083916493262045269589194274484640060967725,99644590122310534830214300657057774201850120060861554527021,0,[1048573,253951,131071,50893,48767,8191,751,1663])
private def e67 : Entry := (253952,599729338085444922791767883449173694011663,181253317835333802821246294072769468476376013071,0,[253951,131071,50893,48767,8191,751,1663])
private def e68 : Entry := (50894,3950674044857127483091164529,111661481314529290489900102032753,1,[50893,8191,751,127,31,1663])
private def e69 : Entry := (11904,10589085670112138461821,1026278372195905793183548029,0,[11903,8191,3181,751,127,1663])
private def e70 : Entry := (8192,8132495759060601091,86220143845745256925443,1,[8191,3181,751,127,31,1663])
private def e71 : Entry := (3968,3657683928558767,13127146998086184111,1,[3967,751,127,37,43,1663])
private def e72 : Entry := (5504,6354498371195567,18209904192202740399,1,[5503,751,127,31,37,1663])
private def e73 : Entry := (131072,302890161211409197423597439918337,29511765578144696698635228116438720769,0,[131071,75181,8191,2971,43,47,1663])
private def e74 : Entry := (524222,80797403971679842660554783607855880847,34101795324062963975219665893352361590889103,0,[524221,131071,23767,127,37,43,47,1663])
private def e75 : Entry := (23768,29768791225514022999771,1893524674168245758240823003,0,[23767,8191,127,37,43,47,1663])
private def e76 : Entry := (27824,48444534478285569730131,2216667522589435003640948307,0,[27823,8191,2971,127,43,1663])
private def e77 : Entry := (8192,4604473188553142685,79670327520017072337309,0,[8191,2971,127,37,43,47,1663])
private def e78 : Entry := (3182,2104333786771557,10414074828546469989,0,[3181,743,127,47,1663])
private def e79 : Entry := (744,1690185599193,3273836789860569,0,[743,127,37,43,47,1663])
private def e80 : Entry := (992,3722327676385,4366584466691553,1,[991,127,37,43,47,1663])
private def e81 : Entry := (762,1837679782215,3353149121243463,0,[761,31,37,43,47,1663])
private def e82 : Entry := (752,1755738569425,3309086714919633,1,[751,127,31,37,43,1663])
private def e83 : Entry := (4,45445535,1119187359,1,[37,43,47,1663])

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
  apply exclude e7 [e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, by simp⟩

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
  apply exclude e13 [e10,e11,e12]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, b11, b12, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 []
  · decide +kernel
  · simp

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
  apply exclude e18 [e17]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b17, by simp⟩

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
  apply exclude e23 [e20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b20, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 [e22,e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b22, b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 [e18,e19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b18, b19, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 [e23,e24,e25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, b24, b25, by simp⟩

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
  apply exclude e30 [e29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b29, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 [e30]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b30, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 [e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 [e26,e27,e28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, b27, b28, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 [e15,e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b15, b16, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 []
  · decide +kernel
  · simp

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
  apply exclude e40 [e32,e33,e34,e35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b32, b33, b34, b35, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 [e37,e38,e39,e40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, b38, b39, b40, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 [e41,e42]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b41, b42, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 [e14]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b14, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 []
  · decide +kernel
  · simp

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
  apply exclude e49 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 [e13,e43,e44,e45,e46,e47,e48,e49]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b13, b43, b44, b45, b46, b47, b48, b49, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 [e51]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b51, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b54 : excluded e54 := by
  apply exclude e54 [e53]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b53, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 [e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b50, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 [e52,e54,e55,e56,e57]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b52, b54, b55, b56, b57, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b59 : excluded e59 := by
  apply exclude e59 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 [e59]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b59, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 [e60]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b60, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 [e61,e62,e63]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b61, b62, b63, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 [e8,e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b8, b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 [e66]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b66, by simp⟩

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
  apply exclude e70 [e67,e68,e69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b67, b68, b69, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 [e58,e64,e65]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b58, b64, b65, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 [e6,e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b6, b7, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 [e74]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b74, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 [e73,e75,e76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b73, b75, b76, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 [e77,e78]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b77, b78, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 [e0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b81 : excluded e81 := by
  apply exclude e81 [e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 [e70,e71,e72]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b70, b71, b72, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e83 := by
  apply exclude e83 [e3,e79,e80,e81,e82]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, b79, b80, b81, b82, by simp⟩

private def baseSet : Finset ℕ := {13,19,37,43,47,1663}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ baseSet)
    (odd : Odd a)
    (balance : (2^a + 1)*1073741824*(∏ p ∈ X, (p+1)) = 2^a*1119187359*(∏ p ∈ X, p)) :
    State 1 [37,43,47,1663] 4 45445535 1119187359 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [37,43,47,1663] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*373062453 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*373062453*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*373062453*(∏ q ∈ X,q)) = 2^a*1119187359*(∏ q ∈ X,q) by ring, ← balance]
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
    have value : Nat.factorization (2^a*373062453) c = if c = 3 then 1 else if c ∈ [37,43,47,1663] then 1 else 0 := by
      rw [show (373062453:ℕ) = 3*37*43*47*1663 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 37).factorization,(by norm_num : Nat.Prime 43).factorization,
        (by norm_num : Nat.Prime 1663).factorization,(by norm_num : Nat.Prime 47).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [37,43,47,1663] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*1073741824*(∏ p ∈ X, A p) = 2^a*1119187359 := by
    have h : ((2:ℚ)^a + 1)*1073741824*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*1119187359*(∏ p ∈ X,(p:ℚ)) := by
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
      if c ∈ X ∨ c ∈ [37,43,47,1663] then 1 else 0 := by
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
    have eq : (2:ℚ)^a * (1073741824 * ∏ p ∈ X, A p) < 2^a*1119187359 := by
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

end SixPrimes

open SixPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h43 h1663 h6143 h6007
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h13 := f 1663 13 h1663 (by norm_num) (by decide) (by decide) (by decide)
  have h19 := f 37 19 h37 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h13,h19,h37,h43,h47,h1663]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*1073741824*(∏ p ∈ X, (p+1)) =
      2^(e+13)*1119187359*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet,prod_insert] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ baseSet := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    refine ⟨pr,?_,miss⟩
    simp at out
    omega
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₂ : p ≠ 6007 := fun e => h6007 (e ▸ mem)
  have absent : p ≠ 6143 := fun e => h6143 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
