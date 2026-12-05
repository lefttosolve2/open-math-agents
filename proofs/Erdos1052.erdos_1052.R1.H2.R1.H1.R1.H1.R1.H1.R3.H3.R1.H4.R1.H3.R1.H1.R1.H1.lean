import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases

/-!
Original prime-forest proof and numerical certificate. Apache-2.0.
The certificate rows are joined by explicit equality transport.
-/

namespace S17FilterData

def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

lemma force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

def moduli : List Nat := [2216815995915207220389404772868255302597595346394157368230651531892382010177796321742917694933761166830884131255795693014841121771174694107717235136163437232693218786029480455155939759255043725887222399647789699107666592898923786517389418988275007301854964045244983483226278167887334839271567977025621829814937011011392075844039786821354129156633673358030752442005524762666132500095580428522276888343785965854170759671404741296190198645408199632763690149905444767866569154863931583926666290532383951819585292299497987781498988828603554098785612333073636047408310885314596473758585590623936113640057050107433825299896076615032716751622113091292772449147046133845858825169880487372776872236819674844169084685410409036624338063914305722616576243688563396545827583449205238602896953103460726209229769706826085919152895858795593942189806050093533973254167669355400904231163780390847365271739499415875439841697042954744135751982004411985248179872749082064242256077672371844114259468426246531060368910787462569238317441912159106291910647671133407260903909025252969055403349496328154995545542349810279075075973043354026613087254038231883728053721499730583034573528074946844933419576380084887414142818031065662371531882110001316840421223587496310487509723165798158260736998849969645809229060701287659130178963,495810467574817649101445448320483004257933168090730155598685331780789741868942792806996408496907037169795313170254081165236290375838177520876649487800904111534595298240935013915258972722897524405514800356896610810446895896439854344941354867716185116293992378086156889367516480137792525995574550730559018990786866586377145045449474747097628672952414774032761285045823509182422255791352217183826797433087337323739737449878629709087621810836832468017386580838217307176103197762306271259381227972920786101303866310090559320495387988214764715530108540335781464126638808897114612725155734918765854869412922656394117695136324473201940086985624938141206675213136223881558712659592208702776078150281444340857388699875638942573986009220181508075046309282378990903743724748153450538738720952101446330333711787824289833933962584216308813982453904381440702296677176342929680622766884330734968026874210753372220029755823503402685422556876040769915939748442269076056747931790425307444434284286898356303755716743687241423488386434915887985685793965768202766321122204622028638445062434159757250306834079513888788344992132534760893385429315454363559847926803718989562673729040168082795764246590568560280684894980752661246170978805789548957777413843887565298155927549708074590589846281664287782597384990080838309,23036556790446818978406570708826604831227155693050428420521010067450243610589143694162962511681342710983894444417763801055585704194345346763912304732905045169940586435837535870672403411453150502041538661010223337409267432374684059614264808410556452447646041326361360905744507027928252422021124352542184201715347965301675798422638186765207628241522286849188448371806498401209356704477212237986834187880578666822944914162360600411662236358901237550361281860875436389058015519048326778123819365735612870417080816152504602079331387190610386475959137146805330533932534074345864727894421196878842216929821835630198381495783979936439736265532047442876706917399961857606065012907282500223463263562299495838639756078202291027523568799468550945094886793767263593300748664657557775474580897413255952611288042825249780808440199158871612854238561793214709425771794216979764777499776779870877405693718314090957628791379082779130458840298009542901491370503770147029479599153689805103346954958697560394675505928626722661519340651848573191525210318688654957128491994115906148424823578989167468781776238169974387899956979452071030336018629434184999716954306919034094876368768923317101231251520580459252269439562215747868894002829005951305835270595309854101593515277169992668576323785587862418119456870598525463,181448325425893927483435080887301233801610450637213335032841422029989822578758637309640722290186232221682921590621720353243474494854229173807680627217921968099565710273876196772477414154257951677830495729896516121829036122898877286277145998339541546180553769703160441556914482099941070218375119025601924959048430332720497047912184930876187780028275859355534287554913426334762555170191970494953380048116941645752243035006624031873326391962558917339314032464872292945266157326942049940369065612697091741703338667854922494838246998630900764145803210164677881307177135154852194315552740428562242190528193536125302853711311492147419232201244316109263570674487370557654654700966611375771070246827501585909624417957710614991023343175141996591767240490490186577249040198205152248128849558331372325953437482233063699485660272714069868822822293801199756113063581732460587680967866006328462817845799369320357986068460564717803765946154001659839636655816805932145529569489884280039449050781842808283507911728616082299712133373828006462999655793410240502506868503026796342962119572835311298382111104047871649499927883696482428618189058013931512515219381913679451874004160070279849413958176722636994725844478412378529560354771769518239159562945834710101122237439329121536595857891630198653554686672291702402629,62490884628936062585876255818307221260351001565448291136473797222733256794403945924278548363780282833898230746602626119424638838641452452753595276419615564945273678594291677324324971966692419169528967487140339359942106714852938631854924874904025306411310501157127221034310814187489860252921529301744331216382508327088291873614006775252821731141884108367769449019732151966080094616495325887933142825836512041764827226414796602935994563148109645245278374002030804238121051810812184388337855012080918628749436980384182774774580059242035724154469402049745275402588544760737511099259460039226507855318410423786851586299629174113173098350328894287150743327612866597153960500217130375863387659911219496031121015966127699558361751142792368435277057427775873643535166951285125802586739209611547633789596301249920963054910195836616623795788274942013916167752928515887771130820896289283770798281573455919764610381260086147027686867984479727341573515810961468877425053324746195871538473384127327890184667596928747550280745627280079984598922895679671194617770421207971207422383149240082282691882208653719556390711411537803640459076475455563513141140495715529379144837948288913316995913526164544605653032353521461483013719487322944399359926387360083069768188838917517450292173125580306094470368392883975788459,334747568665329556079697349375603799399590580905359771941096786749139361306197759588496961449337180887457498667937584728797851143543330869121972917621800244621439744092795225361560538848761635307585422060545784874596000862726437539254719528392984247431923310314840778378696015305534765689929640583415858646931688943212575325661901700590571195524933342728013487955764034302052641781498586207954946713739999057967754195481607482502514904680962858951216332566158055349645797803031082178351551025918390448657669240266716434213247573196192102486339891441273520501646134365539883971347070487198173509363249150394146969130818055788348053138367560458210000988679257833755992705219303633194104481298913681481037227543593040653165375286459410980230294201914558103937797620825427496217949497125237686553627793554803677440270323612198129925116002575872755002616224560873777295063163817309492894882674315272260284908107671508014368206086910950010969790431633225256650466543259411103184809793768317393772959894872069997557380055725154582830962851949307464793098934405873651825184067128382388928441509970292542194489785666072110269579650937728483986726473292025777741267538193251047715939811673864991541186943745209195754175591449698874786838715684702749625649651657358512937099639839128392068967685733173718313,12099111081231988124201079213808953925708118730972182493187235359496911353885186475743440162146667765036145668938797995303647039228548016227578457671616005852238171689864278618912260449114158060286509403246911605195191785565652109882885100569045710541845475969798025836123869249606756626045942136338993482578419881491534092562537707943471487933563337932447681314647229345462720106280400470892582935291763624161593386329455737973521690950418708984019506427358641035951557164376816557958640241077786182158982724632984909518319741727278505668924009040857566544486466794653744879680803054460021930951291587759442785103161398422655530446083587308547358091363382590701612852421739446208702422860202055392308553421176354654100032364932393081715427056409450490220059090135246148222015485582914528767265349130284263843312820314689533583680530461971938013844924747800059491503815673370683878785435125626040972372925900023223809262645932220413894765861391870604381908663317907066111017828421515931844946853138202181118498170639756109099098751611184659781655545142879420306180970329516020611687391048290056253808238572515914530062535791585290356077913840343193049182525633546381919197596822664010030709459325685916320529141651915224744944024395934747626378148498595077626038950169025461428306839132559051729903]

def passMod (P x : Nat) : Bool :=
  force (Nat.gcd x P) fun g => Bool.or (Nat.beq g 1) (Nat.beq g x)

lemma passMod_true (P : Nat) {x : Nat} (hx : x.Prime) : passMod P x = true := by
  unfold passMod
  rw [force_eq]
  rcases (Nat.dvd_prime hx).mp (Nat.gcd_dvd_left x P) with h | h
  · rw [h]; simp
  · rw [h]; simp

def primePass (x : Nat) : Bool :=
  Bool.and (Nat.ble 2 x)
    (Bool.and
      ([2,3,5,7,11,13,17,19,23,29,31,37,41].all fun p =>
        Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p))
      (moduli.all (fun P => passMod P x)))

theorem primePass_true {x : Nat} (hx : x.Prime) : primePass x = true := by
  have passes (p : Nat) (hp : 2 ≤ p) :
      Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p) = true := by
    rw [Bool.or_eq_true]
    by_cases hd : p ∣ x
    · right
      have hpp : p = 1 ∨ p = x := (Nat.dvd_prime hx).mp hd
      have hxp : x = p := (hpp.resolve_left (by omega)).symm
      rw [hxp]
      exact Nat.beq_refl p
    · left
      have hb : Nat.beq (Nat.mod x p) 0 = false := Bool.of_not_eq_true (by
        intro h
        exact hd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)))
      rw [hb]
      rfl
  rw [primePass, Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le hx.two_le, ?_⟩
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    apply passes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  · exact List.all_eq_true.mpr (fun P _ => passMod_true P hx)
end S17FilterData

namespace S17FastLog

def fastLog (n : Nat) : Nat := n.log2

theorem fastLog_eq (n : Nat) : fastLog n = n.log2 := by
  rfl

end S17FastLog

namespace Seed17Search

def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

def primePass (x : Nat) : Bool := S17FilterData.primePass x

def prod (l : List Nat) : Nat := l.foldl (· * ·) 1

def numerator (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => max L (2*r-1) + 1)

def denominator (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => max L (2*r-1) - 1)

def tailOK (rts : List Nat) (c n d L : Nat) : Bool :=
  let P := 2^(S17FastLog.fastLog L + 1)
  n * P * numerator rts L * (L+1)^c * (256*2^80) ≤
    d * (P-4) * denominator rts L * (L-1)^c * (459*2^80-256)

def predictAux (k n d L : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, P =>
    force P fun P =>
    force ((459*2^80-256)*d*(P-4) - (256*2^80)*n*P) fun g =>
    if g == 0 then predictAux k n d L fuel (2*P) else
    force ((2*k*(459*2^80-256)*d*(P-4)+g-1)/g-1) fun raw =>
    force (max L (max (P/2) raw)) fun X =>
    if X < P then some X else predictAux k n d L fuel (2*P)

def upper (rts : List Nat) (c n d : Nat) (fuel L : Nat) : Option Nat :=
  force (L/2) fun L =>
  force ((459*2^80-256)*d - (256*2^80)*n) fun gap =>
  force (2 ^ (Nat.log2 (max L (4*(459*2^80-256)*d/gap+1)) + 1)) fun P =>
  predictAux (rts.length+c) n d L fuel P

def refineUpper (_rts : List Nat) (_c _n _d _fuel _lo hi : Nat) : Nat := hi

def subsets (bound : Nat) : List Nat → Nat → List Nat → List (Nat × List Nat)
  | [], D, S => [(D,S)]
  | r::rs, D, S =>
    force D fun D =>
    subsets bound rs D S ++
      if 2*D*r ≤ bound+1 then subsets bound rs (D*r) (r::S) else []

def candidates (rts : List Nat) (c L X : Nat) : List (Nat × Nat × List Nat) :=
  (subsets X rts 1 []).flatMap fun (D, S) =>
    (List.range (c+1)).flatMap fun j =>
      force (3^j*D) fun m =>
      force (S17FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (S17FastLog.fastLog ((X+1)/m) + 1 - lo)).filterMap fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,17,23,137,547].contains q) &&
            primePass q then some (q,j,S) else none

end Seed17Search

namespace Seed17Forest

open Finset

structure Config (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime
  ne_two : ∀ p ∈ Q, p ≠ 2
  ne_three : ∀ p ∈ Q, p ≠ 3
  closure : ∀ x ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ x + 1 → q ∈ Q
  no_square : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q ^ 2 ∣ ∏ x ∈ Q, (x + 1)
  budget : ∑ x ∈ Q, (x + 1).factorization 3 ≤ 3

def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (fun x => x < L)

def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (fun q => q ∣ x + 1)

def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

lemma mem_below {Q : Finset ℕ} {L x : ℕ} : x ∈ below Q L ↔ x ∈ Q ∧ x < L := by
  simp only [below, mem_filter]

lemma mem_kids {Q : Finset ℕ} {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp only [kids, mem_filter]

lemma mem_roots {Q : Finset ℕ} {L r : ℕ} : r ∈ roots Q L ↔
    (r ∈ Q ∧ r < L) ∧ ∀ p ∈ Q, p < L → ¬ r ∣ p + 1 := by
  simp only [roots, mem_filter, mem_below, and_imp]

lemma Config.odd {Q : Finset ℕ} (h : Config Q) {x : ℕ} (hx : x ∈ Q) : Odd x :=
  (h.prime x hx).odd_of_ne_two (h.ne_two x hx)

lemma Config.parent_unique {Q : Finset ℕ} (h : Config Q) {q x y : ℕ}
    (hq : q ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hqx : q ∣ x + 1) (hqy : q ∣ y + 1) : x = y := by
  by_contra hxy
  have hsub : ({x, y} : Finset ℕ) ⊆ Q := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]; exact hy
  have hd : (x + 1) * (y + 1) ∣ ∏ p ∈ Q, (p + 1) := by
    simpa only [prod_pair hxy] using
      (prod_dvd_prod_of_subset {x, y} Q (fun p : ℕ => p + 1) hsub)
  exact h.no_square q (h.prime q hq) (h.ne_two q hq) (h.ne_three q hq)
    (by rw [pow_two]; exact (mul_dvd_mul hqx hqy).trans hd)

lemma Config.succ_eq {Q : Finset ℕ} (h : Config Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * (3 ^ (x + 1).factorization 3 * ∏ q ∈ kids Q x, q) := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨j, m', h3m', hmm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmm'; exact hm0 hmm'
  have hj : (x + 1).factorization 3 = j := by
    rw [hxm, hmm', Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hm'0, Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h3m']
  have hodd : ¬ 2 ∣ m' := by
    intro h2
    rw [← even_iff_two_dvd] at h2
    apply Nat.not_even_iff_odd.mpr hm
    rw [hmm']
    exact h2.mul_left _
  have hsq : Squarefree m' := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd ((dvd_mul_right 2 2).trans hqq)
    have hq3 : q ≠ 3 := by rintro rfl; exact h3m' ((dvd_mul_right 3 3).trans hqq)
    apply h.no_square q hq hq2 hq3
    have hd : q ^ 2 ∣ x + 1 := by
      rw [pow_two, hxm, hmm']
      exact hqq.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
    exact hd.trans (dvd_prod_of_mem (fun p : ℕ => p + 1) hx)
  have hk : m'.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqm
      have hq3 : q ≠ 3 := by rintro rfl; exact h3m' hqm
      have hd : q ∣ x + 1 := by
        rw [hxm, hmm']
        exact hqm.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
      exact ⟨h.closure x hx q hq hq2 hq3 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime q hqQ
      refine ⟨hq, ?_, hm'0⟩
      rw [hxm, hmm'] at hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow hd)) (h.ne_two q hqQ)
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow hd)) (h.ne_three q hqQ)
        · exact hd
  refine ⟨b, ?_⟩
  rw [hj, ← hk, Nat.prod_primeFactors_of_squarefree hsq, hxm, hmm']

lemma Config.succ_eq_pos {Q : Finset ℕ} (h : Config Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, 0 < b ∧ x + 1 = 2 ^ b * (3 ^ (x + 1).factorization 3 * ∏ q ∈ kids Q x, q) := by
  obtain ⟨b, he⟩ := h.succ_eq hx
  refine ⟨b, ?_, he⟩
  by_contra hn
  have hb : b = 0 := by omega
  have h2 : 2 ∣ x + 1 := by
    obtain ⟨a, ha⟩ := h.odd hx
    exact ⟨a + 1, by omega⟩
  rw [he, hb, pow_zero, one_mul] at h2
  rcases Nat.prime_two.dvd_mul.mp h2 with h2 | h2
  · have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
    norm_num at h23
  · obtain ⟨q, hq, h2q⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h2
    have hqQ := (mem_kids.mp hq).1
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime q hqQ)).mp h2q
    exact h.ne_two q hqQ heq.symm

section step

variable {Q : Finset ℕ} (h : Config Q) {L x : ℕ}
    (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)

include h hx hLx hmin

lemma kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hn
  have h1 : x ≤ q := hmin q hq.1 (not_lt.mp hn)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hqx : q = x := by omega
  have hdx : x ∣ x + 1 := hqx ▸ hq.2
  have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).mp hdx
  have h4 := (h.prime x hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

lemma kids_sub_roots : kids Q x ⊆ roots Q L := by
  intro q hq
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have he := h.parent_unique hq.1 hp hx hd hq.2
  omega

lemma remaining_budget : (x + 1).factorization 3 ≤
    3 - ∑ p ∈ below Q L, (p + 1).factorization 3 := by
  have hnot : x ∉ below Q L := by
    rw [mem_below]
    omega
  have hsub : insert x (below Q L) ⊆ Q := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hx
    · exact (mem_below.mp hp).1
  have hb := le_trans (Finset.sum_le_sum_of_subset hsub
      (f := fun p => (p + 1).factorization 3)) h.budget
  rw [Finset.sum_insert hnot] at hb
  omega

omit h in
lemma below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.mp hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

lemma roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  have hnp : ∀ p ∈ Q, p < x + 1 → ¬ x ∣ p + 1 := by
    intro p hp hpx hd
    have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
    obtain ⟨a, ha⟩ := h.odd hx
    obtain ⟨b, hb⟩ := h.odd hp
    have hpx' : p = x := by omega
    rw [hpx'] at hd
    have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).mp hd
    have h4 := (h.prime x hx).two_le
    have h5 := Nat.le_of_dvd one_pos h3
    omega
  ext r
  simp only [mem_roots, mem_insert, mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.mp hrL)
      omega
  · rintro (rfl | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · exact ⟨⟨hx, Nat.lt_succ_self _⟩, hnp⟩
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.mp hpL)
        have he : p = x := by omega
        rw [he] at hd
        exact hnk ⟨hr, hd⟩

end step

end Seed17Forest

namespace Seed17Search

lemma prod_pos (l : List ℕ) (hl : ∀ r ∈ l, 0 < r) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl r (by simp)) (ih (fun x hx => hl x (by simp [hx])))

lemma subsets_filtered (bound : ℕ) (p : ℕ → Bool) :
    ∀ (l : List ℕ) (D : ℕ) (S : List ℕ),
      (∀ r ∈ l, 0 < r) →
      2 * D * (l.filter p).prod ≤ bound + 1 →
      (D * (l.filter p).prod, (l.filter p).reverse ++ S) ∈ subsets bound l D S := by
  intro l
  induction l with
  | nil => intro D S hl hb; simp [subsets]
  | cons r rs ih =>
    intro D S hl hb
    simp only [subsets, force_eq]
    have hrs : ∀ x ∈ rs, 0 < x := fun x hx => hl x (by simp [hx])
    have hprod : 0 < (rs.filter p).prod := prod_pos _ (fun x hx => hrs x (List.mem_filter.mp hx).1)
    cases hp : p r with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      apply List.mem_append_left
      exact ih D S hrs hb
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.prod_cons] at hb
      have hb' : 2 * D * r ≤ bound + 1 := by nlinarith
      have hi := ih (D*r) (r::S) hrs (by simpa only [Nat.mul_assoc] using hb)
      apply List.mem_append_right
      rw [if_pos hb']
      simpa only [List.filter_cons, hp, ↓reduceIte, List.prod_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append, Nat.mul_assoc] using hi

lemma log2_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) h)

lemma candidates_complete {rts S : List ℕ} {c L X q j b D : ℕ}
    (hS : (D, S) ∈ subsets X rts 1 []) (hD : 0 < D)
    (hj : j ≤ c) (hb : 0 < b) (he : q + 1 = 2^b * (3^j * D))
    (hL : L ≤ q) (hX : q ≤ X)
    (hban : q ∉ [2,3,17,23,137,547])
    (hpass : primePass q = true) :
    (q,j,S) ∈ candidates rts c L X := by
  have hm : 0 < 3^j * D := Nat.mul_pos (by positivity) hD
  have hpow : 2^b ≤ (X+1)/(3^j*D) := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  have hhi : b ≤ Nat.log2 ((X+1)/(3^j*D)) := by
    have hp : 0 < 2^b := by positivity
    exact (Nat.le_log2 (by omega)).mpr hpow
  have hquot : (L+1)/(3^j*D) ≤ 2^b := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (3^j*D), ← he]
    omega
  have hlo : Nat.log2 ((L+1)/(3^j*D)) ≤ b := by
    simpa only [Nat.log2_two_pow] using log2_mono hquot
  rw [candidates, List.mem_flatMap]
  refine ⟨(D,S), hS, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [force_eq, S17FastLog.fastLog_eq]
  rw [List.mem_filterMap]
  refine ⟨b - Nat.log2 ((L+1)/(3^j*D)), ?_, ?_⟩
  · apply List.mem_range.mpr
    omega
  have hbi : Nat.log2 ((L+1)/(3^j*D)) + (b - Nat.log2 ((L+1)/(3^j*D))) = b := by omega
  have hq : 2^b*(3^j*D)-1 = q := by omega
  have hcontains : [2,3,17,23,137,547].contains q = false := by
    simpa using hban
  simp only [hbi, hq, hb, hL, hX, decide_true, hpass,
    hcontains, Bool.not_false, Bool.and_true, if_true]

end Seed17Search

namespace Seed17Forest

open Finset

def rho (Q : Finset ℕ) : ℚ := ∏ q ∈ Q, (1 + 1 / (q : ℚ))

def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

def g (L r : ℕ) : ℚ := hh (aa L r)

def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

def mf (P : ℚ) : ℚ := P / (P - 4)

def mm (L : ℕ) : ℚ := mf (PP L)

lemma hh_anti {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) : hh b ≤ hh a := by
  unfold hh
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

lemma one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

lemma hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx2 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have he : hh (2 * x - 1) = x / (x - 1) := by
    unfold hh
    apply (div_eq_div_iff hx2 hx1).mpr
    ring
  rw [he]
  unfold hh
  rw [← mul_div_assoc, add_mul, one_mul, one_div, inv_mul_cancel₀ hx0]

lemma mf_anti {a b : ℚ} (ha : 4 < a) (hab : a ≤ b) : mf b ≤ mf a := by
  unfold mf
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

lemma one_le_mf {a : ℚ} (ha : 4 < a) : 1 ≤ mf a := by
  unfold mf
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

lemma mers_ineq {y : ℚ} (hy : 4 < y) : y / (y - 2) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
  nlinarith

lemma aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have hn : 4 ≤ aa L r := hL.trans (le_max_left _ _)
  have hq : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast hn
  linarith

lemma one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r :=
  one_le_hh (aa_cast_gt hL r)

lemma g_anti {L M : ℕ} (hL : 4 ≤ L) (hLM : L ≤ M) (r : ℕ) : g M r ≤ g L r := by
  apply hh_anti (aa_cast_gt hL r)
  exact_mod_cast (max_le_max hLM (le_refl (2 * r - 1)))

lemma g_step_eq {x : ℕ} (hx : 2 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have hm : aa (x + 1) x = 2 * x - 1 := max_eq_right (by omega)
  have hcast : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * x)]
    norm_num
  have hqx : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  unfold g
  rw [hm, hcast]
  exact hh_step (by linarith)

lemma g_step {L x r : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hr : 2 * r - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L r := by
  rw [g_step_eq (by omega : 2 ≤ x)]
  apply hh_anti (aa_cast_gt hL r)
  exact_mod_cast (max_le hLx hr)

lemma PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

lemma PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  exact_mod_cast (lt_of_le_of_lt hL (PP_gt L))

lemma PP_mono {L M : ℕ} (hL : L ≠ 0) (hLM : L ≤ M) : PP L ≤ PP M := by
  unfold PP
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hl := Nat.log2_self_le hL
  have hm : M < 2 ^ (M.log2 + 1) := Nat.lt_log2_self
  have he : 2 ^ L.log2 < 2 ^ (M.log2 + 1) := lt_of_le_of_lt (hl.trans hLM) hm
  have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  omega

lemma one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

lemma mm_anti {L M : ℕ} (hL : 4 ≤ L) (hLM : L ≤ M) : mm M ≤ mm L := by
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast (PP_mono (by omega : L ≠ 0) hLM)

lemma mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (he : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have hnext : PP (x + 1) = 2 * 2 ^ b := by
    simp only [PP, he, Nat.log2_two_pow, pow_succ]
    omega
  have hlim : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hl := Nat.log2_self_le (by omega : L ≠ 0)
    have he' : 2 ^ L.log2 < 2 ^ b := by omega
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he'
    omega
  have hp : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by exact_mod_cast he.symm
  have hx : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hL.trans hLx
  have hp4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by linarith
  have hhx : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    rw [hp]
    unfold hh
    congr 1
    ring
  have hmx : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [hnext]
    norm_num
  rw [hhx, hmx]
  apply (mers_ineq hp4).trans
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast hlim

lemma one_le_prod {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, 1 ≤ f i) : 1 ≤ ∏ i ∈ S, f i := by
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (fun i hi => (show (0 : ℚ) ≤ 1 by decide)) hf)

lemma rho_nonneg (Q : Finset ℕ) : 0 ≤ rho Q :=
  Finset.prod_nonneg (fun p hp => by positivity)

lemma rho_mono {S T : Finset ℕ} (h : S ⊆ T) : rho S ≤ rho T := by
  have hS := rho_nonneg S
  have hT : 1 ≤ ∏ q ∈ T \ S, (1 + 1 / (q : ℚ)) :=
    one_le_prod _ _ (fun q hq => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  have he : (∏ q ∈ T \ S, (1 + 1 / (q : ℚ))) * rho S = rho T := Finset.prod_sdiff h
  nlinarith

lemma hhL_ge {L x : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) : hh (x : ℚ) ≤ hh (L : ℚ) := by
  have hL' : (4 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  apply hh_anti (by linarith)
  exact_mod_cast hLx

lemma one_le_hhL {L : ℕ} (hL : 4 ≤ L) : 1 ≤ hh (L : ℚ) := by
  have hL' : (4 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  exact one_le_hh (by linarith)

lemma tail_key {Q : Finset ℕ} (h : Config Q) {L x c : ℕ}
    (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
    (hjc : (x + 1).factorization 3 ≤ c) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) *
      hh ((x + 1 : ℕ) : ℚ) ^ (c - (x + 1).factorization 3) ≤
      (∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c := by
  set j := (x + 1).factorization 3
  have hx4 : 4 ≤ x := hL.trans hLx
  have hx14 : 4 ≤ x + 1 := by omega
  have hH := one_le_hhL hL
  have hH0 := le_trans zero_le_one hH
  have hH1 := one_le_hhL hx14
  have hH10 := le_trans zero_le_one hH1
  have hmL := le_trans zero_le_one (one_le_mm hL)
  have hm1 := le_trans zero_le_one (one_le_mm hx14)
  have hmle := mm_anti hL (by omega : L ≤ x + 1)
  have hhule := hhL_ge hL (by omega : L ≤ x + 1)
  have hpow (t : ℕ) : hh ((x + 1 : ℕ) : ℚ) ^ t ≤ hh (L : ℚ) ^ t :=
    pow_le_pow_left₀ hH10 hhule t
  have hrootprod : 1 ≤ ∏ r ∈ kids Q x, g L r :=
    one_le_prod _ _ (fun r hr => one_le_g hL r)
  have hrootprod0 := le_trans zero_le_one hrootprod
  rw [g_step_eq (by omega : 2 ≤ x)]
  obtain ⟨b, hb⟩ := h.succ_eq hx
  by_cases hj : j = 0
  · rw [hj, Nat.sub_zero]
    by_cases hempty : kids Q x = ∅
    · rw [hempty, Finset.prod_empty, one_mul]
      have hj' : (x + 1).factorization 3 = 0 := hj
      rw [hempty, Finset.prod_empty, mul_one, hj', pow_zero, mul_one] at hb
      calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ c
          ≤ mm L * hh ((x + 1 : ℕ) : ℚ) ^ c :=
            mul_le_mul_of_nonneg_right (mm_step hL hLx hb) (pow_nonneg hH10 _)
        _ ≤ mm L * hh (L : ℚ) ^ c := mul_le_mul_of_nonneg_left (hpow c) hmL
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hrQ := (mem_kids.mp hr).1
      have hrd := (mem_kids.mp hr).2
      have hrx : 2 * r - 1 ≤ x := by
        obtain ⟨t, ht⟩ := hrd
        obtain ⟨a, ha⟩ := h.odd hx
        obtain ⟨b, hb⟩ := h.odd hrQ
        have ht2 : 2 ≤ t := by
          by_contra hn
          have ht' : t = 0 ∨ t = 1 := by omega
          rcases ht' with rfl | rfl <;> omega
        have hmul := Nat.mul_le_mul_left r ht2
        omega
      have hgstep := g_step hL hLx hrx
      rw [g_step_eq (by omega : 2 ≤ x)] at hgstep
      have hgprod : g L r ≤ ∏ r ∈ kids Q x, g L r := by
        rw [← Finset.mul_prod_erase _ _ hr]
        have hrest := one_le_prod ((kids Q x).erase r) (g L)
          (fun s hs => one_le_g hL s)
        exact le_mul_of_one_le_right (le_trans zero_le_one (one_le_g hL r)) hrest
      have hhprod := hgstep.trans hgprod
      apply mul_le_mul
      · exact mul_le_mul hhprod hmle hm1 hrootprod0
      · exact hpow c
      · exact pow_nonneg hH10 _
      · exact mul_nonneg hrootprod0 hmL
  · have hj1 : 1 ≤ j := by omega
    have hhx := hhL_ge hL hLx
    have hpowexp : hh (L : ℚ) ^ (c - j) ≤ hh (L : ℚ) ^ (c - 1) :=
      pow_le_pow_right₀ hH (by omega)
    have he : hh (L : ℚ) * hh (L : ℚ) ^ (c - 1) = hh (L : ℚ) ^ c := by
      rw [← pow_succ']
      congr 1
      omega
    calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j)
        ≤ hh (L : ℚ) * mm L * hh (L : ℚ) ^ (c - 1) :=
          mul_le_mul (mul_le_mul hhx hmle hm1 hH0) ((hpow _).trans hpowexp)
            (pow_nonneg hH10 _) (mul_nonneg hH0 hmL)
      _ = mm L * hh (L : ℚ) ^ c := by rw [← he]; ring
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hmL hrootprod) (pow_nonneg hH0 _)

lemma tail_bound {Q : Finset ℕ} (h : Config Q) :
    ∀ k L c : ℕ, 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
      (∑ p ∈ Q.filter (L ≤ ·), (p + 1).factorization 3) ≤ c →
      rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
  intro k
  induction k with
  | zero =>
    intro L c hL hcard hcap
    have hempty : Q.filter (L ≤ ·) = ∅ := Finset.card_eq_zero.mp (by omega)
    have he : below Q L = Q := by
      ext p
      rw [mem_below]
      refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
      by_contra hn
      have hmem : p ∈ Q.filter (L ≤ ·) := mem_filter.mpr ⟨hp, by omega⟩
      rw [hempty] at hmem
      exact notMem_empty p hmem
    rw [he]
    have hP := one_le_prod (roots Q L) (g L) (fun r hr => one_le_g hL r)
    have hM := one_le_mm hL
    have hH : 1 ≤ hh (L : ℚ) ^ c := one_le_pow₀ (one_le_hhL hL)
    have hrho := rho_nonneg Q
    have hPM : 1 ≤ (∏ r ∈ roots Q L, g L r) * mm L := by
      simpa using mul_le_mul hP hM zero_le_one (le_trans zero_le_one hP)
    have hPMH : 1 ≤ (∏ r ∈ roots Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
      simpa using mul_le_mul hPM hH zero_le_one (le_trans zero_le_one hPM)
    have hh := mul_le_mul_of_nonneg_left hPMH hrho
    simpa only [mul_one, mul_assoc] using hh
  | succ k ih =>
    intro L c hL hcard hcap
    by_cases hempty : Q.filter (L ≤ ·) = ∅
    · exact ih L c hL (by rw [hempty]; simp) hcap
    · have hne : (Q.filter (L ≤ ·)).Nonempty := nonempty_iff_ne_empty.mpr hempty
      let x := (Q.filter (L ≤ ·)).min' hne
      have hxF : x ∈ Q.filter (L ≤ ·) := min'_mem _ hne
      have hx := (mem_filter.mp hxF).1
      have hLx := (mem_filter.mp hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := by
        intro y hy hLy
        exact min'_le _ _ (mem_filter.mpr ⟨hy, hLy⟩)
      have hsplit : Q.filter (L ≤ ·) = insert x (Q.filter (x + 1 ≤ ·)) := by
        ext y
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, hLy⟩
          have hxy := hmin y hy hLy
          by_cases he : y = x
          · exact Or.inl he
          · exact Or.inr ⟨hy, by omega⟩
        · rintro (rfl | ⟨hy, hxy⟩)
          · exact ⟨hx, hLx⟩
          · exact ⟨hy, by omega⟩
      have hxn : x ∉ Q.filter (x + 1 ≤ ·) := by simp
      rw [hsplit, sum_insert hxn] at hcap
      rw [hsplit, card_insert_of_notMem hxn] at hcard
      set j := (x + 1).factorization 3
      have hi := ih (x + 1) (c - j) (by omega) (by omega) (by omega)
      have hxnb : x ∉ below Q L := by
        intro hm
        have hlt := (mem_below.mp hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := by
        intro hm
        have hlt := (mem_roots.mp (mem_sdiff.mp hm).1).1.2
        omega
      have hks := kids_sub_roots h hx hLx hmin
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        exact prod_insert hxnb
      rw [below_succ hx hLx hmin, hrho, roots_succ h hx hLx hmin, prod_insert hxnr] at hi
      have hC : (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) ≤
          ∏ r ∈ roots Q L \ kids Q x, g L r :=
        prod_le_prod (fun r hr => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r hr => g_anti hL (by omega) r)
      have hA := rho_nonneg (below Q L)
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        prod_nonneg (fun r hr => le_trans zero_le_one (one_le_g hL r))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) *
          hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := by
        apply mul_nonneg
        · apply mul_nonneg
          · exact mul_nonneg (by positivity) (le_trans zero_le_one (one_le_g (by omega) x))
          · exact le_trans zero_le_one (one_le_mm (by omega))
        · exact pow_nonneg (le_trans zero_le_one (one_le_hhL (by omega))) _
      have hkey := tail_key h hL hx hLx hmin (by omega : (x + 1).factorization 3 ≤ c)
      have hprod : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r) =
          ∏ r ∈ roots Q L, g L r := prod_sdiff hks
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
            (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
            mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := hi
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
            ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) *
              hh ((x + 1 : ℕ) : ℚ) ^ (c - j)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
            ((∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC hA) hkey hK0 (mul_nonneg hA hC0)
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
          rw [← hprod]
          ring

end Seed17Forest

namespace Seed17Search

open Finset Seed17Forest

structure Inv (Q : Finset ℕ) (required L : ℕ) (rts : List ℕ)
    (c n d : ℕ) (seen : Bool) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p+1)
  hd : d = ∏ p ∈ below Q L, p
  hc : (∑ p ∈ below Q L, (p+1).factorization 3) + c = 3
  hs : seen = true ↔ required = 0 ∨ required ∈ below Q L
  hL : 4 ≤ L

lemma Inv.rho_eq {Q : Finset ℕ} (h : Config Q) {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen) :
    rho (below Q L) = (n : ℚ)/d ∧ 0 < d := by
  have hp : ∀ p ∈ below Q L, 0 < p :=
    fun p hp => (h.prime p (mem_below.mp hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp'
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hp').ne'
    field_simp
  · rw [i.hd]
    exact Finset.prod_pos hp

lemma Inv.tail_budget {Q : Finset ℕ} (h : Config Q) {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen) :
    ∑ p ∈ Q.filter (L ≤ ·), (p+1).factorization 3 ≤ c := by
  have hs := Finset.sum_filter_add_sum_filter_not Q (fun p => p < L)
    (fun p => (p+1).factorization 3)
  simp only [not_lt] at hs
  have hi := i.hc
  have hb := h.budget
  unfold below at hi
  omega

lemma Inv.advance {Q : Finset ℕ} {required L L' c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (hLL : L ≤ L') (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) :
    Inv Q required L' rts c n d seen := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by by_contra hn; have := hno y hy (by omega); omega⟩
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by unfold roots; rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn,
    by rw [hb]; exact i.hd, by rw [hb]; exact i.hc,
    by rw [hb]; exact i.hs, i.hL.trans hLL⟩

lemma Inv.step {Q : Finset ℕ} (h : Config Q) {required L c n d x j : ℕ}
    {rts S : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
    (hS : ∀ r, r ∈ S ↔ r ∈ kids Q x) (hj : j = (x+1).factorization 3) :
    Inv Q required (x+1) (x :: rts.filter (fun r => !S.contains r))
      (c-j) (n*(x+1)) (d*x) (seen || x == required) := by
  have hb := below_succ hx hLx hmin
  have hr := roots_succ h hx hLx hmin
  have hxn : x ∉ below Q L := by rw [mem_below]; omega
  have hxr : x ∉ rts := by
    intro hh
    have hh' := (mem_roots.mp ((i.mem x).mp hh)).1.2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by have := i.hL; omega⟩
  · exact List.nodup_cons.mpr ⟨fun hh => hxr (List.mem_filter.mp hh).1, i.nodup.filter _⟩
  · intro r
    rw [hr]
    simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, i.mem, hS, Finset.mem_insert, Finset.mem_sdiff]
  · rw [hb, Finset.prod_insert hxn, i.hn]
    exact Nat.mul_comm _ _
  · rw [hb, Finset.prod_insert hxn, i.hd]
    exact Nat.mul_comm _ _
  · rw [hb, Finset.sum_insert hxn, ← hj]
    have hcap := remaining_budget h hx hLx hmin
    have hi := i.hc
    omega
  · rw [hb]
    simp only [Bool.or_eq_true, beq_iff_eq, i.hs, Finset.mem_insert]
    tauto

end Seed17Search

namespace Seed17Search

open Finset Seed17Forest

lemma next_candidate {Q : Finset ℕ} (h : Config Q) {required L c n d x X : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
    (hX : x ≤ X) (hban : x ∉ [2, 3, 17, 23, 137, 547]) (hpass : primePass x = true) :
    ∃ S : List ℕ, (x, (x + 1).factorization 3, S) ∈ candidates rts c L X ∧
      (∀ r, r ∈ S ↔ r ∈ kids Q x) := by
  let pred : ℕ → Bool := fun r => decide (r ∈ kids Q x)
  let t := rts.filter pred
  have hmem : ∀ r, r ∈ t ↔ r ∈ kids Q x := by
    intro r
    change r ∈ rts.filter pred ↔ _
    simp only [List.mem_filter, pred, decide_eq_true_eq]
    refine ⟨And.right, fun hr => ⟨?_, hr⟩⟩
    exact (i.mem r).mpr (kids_sub_roots h hx hLx hmin hr)
  have hfin : t.toFinset = kids Q x := by
    ext r
    simpa only [List.mem_toFinset] using hmem r
  have hnodup : t.Nodup := i.nodup.filter pred
  have hprod : t.prod = ∏ r ∈ kids Q x, r := by
    rw [← hfin]
    symm
    simpa only [List.map_id'] using (List.prod_toFinset (fun r : ℕ => r) hnodup)
  have hrts : ∀ r ∈ rts, 0 < r := by
    intro r hr
    exact (h.prime r (mem_roots.mp ((i.mem r).mp hr)).1.1).pos
  have hprodpos : 0 < t.prod := prod_pos _ (fun r hr => hrts r (List.mem_filter.mp hr).1)
  obtain ⟨b, hb, he⟩ := h.succ_eq_pos hx
  rw [← hprod] at he
  have hj : (x + 1).factorization 3 ≤ c := by
    have hc := remaining_budget h hx hLx hmin
    have hi := i.hc
    omega
  have htwo : 2 ≤ 2 ^ b := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    simpa only [pow_one] using hp
  have hdp : t.prod ≤ 3 ^ (x + 1).factorization 3 * t.prod :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hbnd : 2 * 1 * t.prod ≤ X + 1 := by
    have hp := Nat.mul_le_mul htwo hdp
    rw [← he] at hp
    omega
  have hsub : (t.prod, t.reverse) ∈ subsets X rts 1 [] := by
    simpa only [one_mul, List.append_nil] using
      (subsets_filtered X pred rts 1 [] hrts hbnd)
  refine ⟨t.reverse, candidates_complete hsub hprodpos hj hb he hLx hX hban hpass, ?_⟩
  intro r
  simpa only [List.mem_reverse] using hmem r

end Seed17Search

namespace Seed17Search

open Seed17Forest

lemma prod_eq_listProd (l : List ℕ) : prod l = l.prod := by
  exact List.prod_eq_foldl.symm

lemma denominator_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    0 < denominator rts L := by
  induction rts with
  | nil => simp [denominator, prod_eq_listProd]
  | cons r rs ih =>
    have ha : 0 < max L (2*r-1) - 1 := by
      have := le_max_left L (2*r-1)
      omega
    simpa only [denominator, prod_eq_listProd, List.map_cons, List.prod_cons] using
      Nat.mul_pos ha ih

lemma g_as_ratio {L : ℕ} (hL : 4 ≤ L) (r : ℕ) :
    g L r = ((max L (2*r-1) + 1 : ℕ) : ℚ) /
      ((max L (2*r-1) - 1 : ℕ) : ℚ) := by
  have ha : 1 ≤ max L (2*r-1) := by
    have := le_max_left L (2*r-1)
    omega
  simp only [g, hh, aa, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]

lemma list_g_ratio {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (numerator rts L : ℚ) / (denominator rts L : ℚ) := by
  induction rts with
  | nil => simp [numerator, denominator, prod_eq_listProd]
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, g_as_ratio hL, ih]
    simp only [numerator, denominator, prod_eq_listProd, List.map_cons,
      List.prod_cons, Nat.cast_mul]
    exact div_mul_div_comm _ _ _ _

lemma tailOK_sound {rts : List ℕ} {c n d L : ℕ}
    (hL : 4 ≤ L) (hd : 0 < d) (hok : tailOK rts c n d L = true) :
    (n : ℚ) / d * (rts.map (g L)).prod * mm L * hh (L : ℚ)^c ≤
      (459 : ℚ) / 256 - 1 / 2^80 := by
  have hP : 4 < PP L := lt_of_le_of_lt hL (PP_gt L)
  have hL1 : 1 ≤ L := by omega
  have hP4 : 4 ≤ PP L := by omega
  have hden : 0 < denominator rts L := denominator_pos hL rts
  have hLq : (0 : ℚ) < (L : ℚ) - 1 := by
    have h : (1 : ℚ) < (L : ℚ) := by exact_mod_cast (show 1 < L by omega)
    linarith
  have hPq : (0 : ℚ) < (PP L : ℚ) - 4 := by
    have h : (4 : ℚ) < (PP L : ℚ) := by exact_mod_cast hP
    linarith
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hDq : (0 : ℚ) < (denominator rts L : ℚ) := by exact_mod_cast hden
  have hdenQ : (0 : ℚ) < (d : ℚ) * ((PP L : ℚ) - 4) *
      (denominator rts L : ℚ) * ((L : ℚ)-1)^c :=
    mul_pos (mul_pos (mul_pos hdq hPq) hDq) (pow_pos hLq _)
  have hscale : (0 : ℚ) < ((256 * 2^80 : ℕ) : ℚ) := by norm_num
  have hconst : (459 : ℚ) / 256 - 1 / 2^80 =
      ((459 * 2^80 - 256 : ℕ) : ℚ) / ((256 * 2^80 : ℕ) : ℚ) := by norm_num
  have hnat : n * PP L * numerator rts L * (L+1)^c * (256*2^80) ≤
      d * (PP L-4) * denominator rts L * (L-1)^c * (459*2^80-256) := by
    simpa only [tailOK, S17FastLog.fastLog_eq, PP, decide_eq_true_eq] using hok
  have hrat : (n : ℚ) * (PP L : ℚ) * (numerator rts L : ℚ) *
      ((L : ℚ)+1)^c * ((256*2^80 : ℕ) : ℚ) ≤
      (d : ℚ) * ((PP L : ℚ)-4) * (denominator rts L : ℚ) *
      ((L : ℚ)-1)^c * ((459*2^80-256 : ℕ) : ℚ) := by
    have hh : ((n * PP L * numerator rts L * (L+1)^c * (256*2^80) : ℕ) : ℚ) ≤
        ((d * (PP L-4) * denominator rts L * (L-1)^c * (459*2^80-256) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hP4, Nat.cast_sub hL1, Nat.cast_ofNat] using hh
  rw [list_g_ratio hL, mm, mf, hh, div_pow, hconst]
  have hid : (n : ℚ) / d * ((numerator rts L : ℚ) / (denominator rts L : ℚ)) *
      ((PP L : ℚ) / ((PP L : ℚ)-4)) * (((L : ℚ)+1)^c / ((L : ℚ)-1)^c) =
      ((n : ℚ) * (PP L : ℚ) * (numerator rts L : ℚ) * ((L : ℚ)+1)^c) /
      ((d : ℚ) * ((PP L : ℚ)-4) * (denominator rts L : ℚ) * ((L : ℚ)-1)^c) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid]
  apply (div_le_div_iff₀ hdenQ hscale).mpr
  calc _ ≤ (d : ℚ) * ((PP L : ℚ)-4) * (denominator rts L : ℚ) *
        ((L : ℚ)-1)^c * ((459*2^80-256 : ℕ) : ℚ) := hrat
    _ = _ := mul_comm _ _

end Seed17Search

namespace Seed17Search

open Finset Seed17Forest

def limit : ℚ := 459/256 - 1/2^80

theorem tail_closes {Q : Finset ℕ} (h : Config Q) {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (ht : tailOK rts c n d L = true) : rho Q ≤ limit := by
  obtain ⟨hρ, hd⟩ := i.rho_eq h
  have hb := tail_bound h _ L c i.hL le_rfl (i.tail_budget h)
  have hr : roots Q L = rts.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using (i.mem r).symm
  rw [hr, List.prod_toFinset _ i.nodup, hρ] at hb
  exact hb.trans (tailOK_sound i.hL hd ht)

lemma ratio_over {n d : ℕ} (hd : 0 < d) (hr : 459*d < 256*n) :
    (459:ℚ)/256 < (n:ℚ)/d := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hrq : (459:ℚ)*d < 256*n := by exact_mod_cast hr
  apply (div_lt_div_iff₀ (by norm_num) hdq).mpr
  nlinarith

lemma ratio_below {n d : ℕ} (hd : 0 < d)
    (hr : ¬ (459*2^80-256)*d ≤ (256*2^80)*n) :
    (n:ℚ)/d < limit := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hrq : (256*(2:ℚ)^80)*n < (459*(2:ℚ)^80-256)*d := by
    norm_num at hr ⊢
    exact_mod_cast hr
  unfold limit
  rw [div_lt_iff₀ hdq]
  norm_num at hrq ⊢
  linarith

lemma init_global {Q : Finset ℕ} (h : Config Q) :
    Inv Q 0 5 [] 3 1 1 true := by
  have hb : below Q 5 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqQ, hq5⟩ := mem_below.mp hq
    have hq2 := (h.prime q hqQ).two_le
    have hq3 := h.ne_three q hqQ
    obtain ⟨a, ha⟩ := h.odd hqQ
    omega
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro r
    simp [roots,hb]
  · rw [hb]; simp
  · rw [hb]; simp
  · rw [hb]; simp
  · simp

end Seed17Search

namespace S17ChunkCore

variable {S : Type}

def eval (g : S → Bool) : Option (List (Option S)) → Bool
  | none => false
  | some l => l.all fun
    | none => true
    | some s => g s

def cut (step : S → Option (List (Option S))) (hole : S → Bool) : Nat → S → Bool
  | 0, _ => false
  | fuel+1, s => if hole s then true else eval (cut step hole fuel) (step s)

lemma eval_mono {f g : S → Bool} (h : ∀ s, f s = true → g s = true)
    {o : Option (List (Option S))} (ho : eval f o = true) : eval g o = true := by
  cases o with
  | none => simp [eval] at ho
  | some l =>
    rw [eval, List.all_eq_true] at ho ⊢
    intro o hom
    cases o with
    | none => rfl
    | some s => exact h s (ho _ hom)

end S17ChunkCore


namespace Seed17Search

def forceList {α : Type} (xs : List Nat) (f : List Nat → α) : α :=
  match xs with
  | [] => f []
  | x :: xs => force x fun x => forceList xs fun xs => f (x :: xs)

@[simp] theorem forceList_eq {α : Type} (xs : List Nat) (f : List Nat → α) :
    forceList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [forceList, force_eq]
    exact ih (fun ys => f (x :: ys))

structure State where
  rts : List Nat
  c : Nat
  L : Nat
  n : Nat
  d : Nat
  seen : Bool

def oneStep (required : Nat) : State → Option (List (Option State))
  | ⟨rts, c, L, n, d, seen⟩ =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if (!seen && required < L) || 459*d < 256*n then some [] else
    if (459*2^80-256)*d ≤ (256*2^80)*n then none else
    if tailOK rts c n d L then some [] else
    match upper rts c n d 100 (2*L) with
    | none => none
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then none else
      let X := if seen then X else min X required
      some ((candidates rts c L X).map fun (q,j,S) =>
        let rts' := q :: rts.filter (fun r => !S.contains r)
        some ⟨rts', c-j, q+1, n*(q+1), d*q, seen || q == required⟩)

end Seed17Search


namespace Seed17Search

def eqRoots : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Bool.and (Nat.beq x y) (eqRoots xs ys)
  | _, _ => false

lemma eqRoots_iff (xs ys : List Nat) : eqRoots xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqRoots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqRoots]
    | cons y ys => simp only [eqRoots, Bool.and_eq_true, Nat.beq_eq, ih, List.cons.injEq]

lemma bool_eq_iff (a b : Bool) : cond a b (Bool.not b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

def eqState (s t : State) : Bool :=
  Bool.and (eqRoots s.rts t.rts)
    (Bool.and (Nat.beq s.c t.c)
      (Bool.and (Nat.beq s.L t.L)
        (Bool.and (Nat.beq s.n t.n)
          (Bool.and (Nat.beq s.d t.d) (cond s.seen t.seen (Bool.not t.seen))))))

lemma eqState_iff (s t : State) : eqState s t = true ↔ s = t := by
  cases s
  cases t
  simp only [eqState, Bool.and_eq_true, Nat.beq_eq, eqRoots_iff, bool_eq_iff,
    State.mk.injEq]

def hole (holes : List State) (s : State) : Bool := holes.any (eqState s)

lemma hole_iff (holes : List State) (s : State) : hole holes s = true ↔ s ∈ holes := by
  simp only [hole, List.any_eq_true, eqState_iff]
  constructor
  · rintro ⟨t, ht, hst⟩
    exact hst ▸ ht
  · intro hs
    exact ⟨s, hs, rfl⟩

def stateOf (selected roots : List Nat) (c : Nat) (seen : Bool) : State :=
  ⟨roots, c, Nat.succ (selected.foldl max 4),
    (selected.map Nat.succ).foldl Nat.mul 1,
    selected.foldl Nat.mul 1, seen⟩

end Seed17Search


namespace Seed17Search

def allSubsets (bound : Nat) : List Nat → Nat → List Nat →
    (Nat × List Nat → Bool) → Bool
  | [], D, S, f => f (D,S)
  | r :: rs, D, S, f =>
    force D fun D =>
    allSubsets bound rs D S f &&
      (if 2*D*r ≤ bound+1 then allSubsets bound rs (D*r) (r::S) f else true)

lemma allSubsets_eq (bound : Nat) (rs : List Nat) (D : Nat) (S : List Nat)
    (f : Nat × List Nat → Bool) :
    allSubsets bound rs D S f = (subsets bound rs D S).all f := by
  induction rs generalizing D S with
  | nil => simp [allSubsets, subsets]
  | cons r rs ih =>
    simp only [allSubsets, subsets, force_eq, List.all_append, ih]
    split_ifs <;> rfl

def allCandidates (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) : Bool :=
  allSubsets X rts 1 [] fun (D, S) =>
    (List.range (c+1)).all fun j =>
      force (3^j*D) fun m =>
      force (S17FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (S17FastLog.fastLog ((X+1)/m) + 1 - lo)).all fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,17,23,137,547].contains q) &&
            primePass q then f (q,j,S) else true

lemma allCandidates_eq (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = (candidates rts c L X).all f := by
  simp only [allCandidates, allSubsets_eq, candidates, force_eq,
    List.all_flatMap, List.all_filterMap]
  congr 1
  funext ds
  rcases ds with ⟨D, S⟩
  congr 1
  funext j
  congr 1
  funext i
  split_ifs <;> rfl

def runH (required : Nat) (hole : State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, rts, c, L, n, d, seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if hole ⟨rts,c,L,n,d,seen⟩ then true else
    if (!seen && required < L) || 459*d < 256*n then true else
    if (459*2^80-256)*d ≤ (256*2^80)*n then false else
    if tailOK rts c n d L then true else
    match upper rts c n d 100 (2*L) with
    | none => false
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then false else
      let X := if seen then X else min X required
      allCandidates rts c L X fun (q,j,S) =>
        let rts' := q :: rts.filter (fun r => !S.contains r)
        runH required hole fuel rts' (c-j) (q+1) (n*(q+1)) (d*q)
          (seen || q == required)

lemma runH_succ_eq (required : Nat) (hole : State → Bool) (fuel : Nat) (s : State) :
    runH required hole (fuel+1) s.rts s.c s.L s.n s.d s.seen =
      if hole s then true else S17ChunkCore.eval
        (fun t => runH required hole fuel t.rts t.c t.L t.n t.d t.seen)
        (oneStep required s) := by
  cases s with
  | mk rts c L n d seen =>
    simp only [runH, oneStep, force_eq, forceList_eq]
    split_ifs <;> try rfl
    all_goals
      cases hu : upper rts c n d 100 (2*L) with
      | none => rfl
      | some hi =>
        dsimp only
        split_ifs <;> try rfl
        rw [allCandidates_eq]
        simp only [S17ChunkCore.eval, List.all_map, Function.comp_def]

lemma cut_eq_runH (required : Nat) (hole : State → Bool) (fuel : Nat) (s : State) :
    S17ChunkCore.cut (oneStep required) hole fuel s =
      runH required hole fuel s.rts s.c s.L s.n s.d s.seen := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [S17ChunkCore.cut, runH_succ_eq required hole fuel s]
    have hf : S17ChunkCore.cut (oneStep required) hole fuel =
        fun t => runH required hole fuel t.rts t.c t.L t.n t.d t.seen := funext ih
    rw [hf]

end Seed17Search

namespace Seed17Search

open Finset Seed17Forest

theorem runH_contradiction {Q : Finset ℕ} (h : Config Q) {required : ℕ}
    (hp : required = 0 ∨ required ∈ Q) (hban : ∀ x ∈ Q, x ∉ [2,3,17,23,137,547])
    (hpass : ∀ x ∈ Q, primePass x = true)
    (hlo : limit < rho Q) (hhi : rho Q ≤ (459:ℚ)/256)
    (hole : State → Bool)
    (hholes : ∀ rts c L n d seen, Inv Q required L rts c n d seen →
      hole ⟨rts,c,L,n,d,seen⟩ = false) :
    ∀ fuel rts c L n d seen,
      Inv Q required L rts c n d seen →
      runH required hole fuel rts c L n d seen = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro rts c L n d seen i hr
    simp only [runH, Bool.false_eq_true] at hr
  | succ fuel ih =>
    intro rts c L n d seen i hr
    obtain ⟨hρ, hd⟩ := i.rho_eq h
    have hmon : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    rw [runH] at hr
    simp only [force_eq, forceList_eq, hholes _ _ _ _ _ _ i, Bool.false_eq_true, if_false] at hr
    by_cases hstop : (!seen && decide (required < L) || decide (459*d < 256*n)) = true
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hstop
      rcases hstop with ⟨hs, hreq⟩ | hbig
      · have hs' := i.hs.mpr (hp.elim Or.inl (fun hm => Or.inr (mem_below.mpr ⟨hm, hreq⟩)))
        simp [hs] at hs'
      · have hg := ratio_over hd hbig
        rw [← hρ] at hg
        exact (not_lt_of_ge (hmon.trans hhi)) hg
    rw [if_neg hstop] at hr
    by_cases hnear : (459*2^80-256)*d ≤ (256*2^80)*n
    · rw [if_pos hnear] at hr
      cases hr
    rw [if_neg hnear] at hr
    by_cases htail : tailOK rts c n d L = true
    · exact (not_le_of_gt hlo) (tail_closes h i htail)
    rw [if_neg htail] at hr
    have hpartial : (n:ℚ)/d < limit := ratio_below hd hnear
    cases hu : upper rts c n d 100 (2*L) with
    | none => simp [hu] at hr
    | some hi =>
      simp only [hu] at hr
      let X := refineUpper rts c n d 2 (max L (hi/2)) hi
      change (if X < L || !tailOK rts c n d X then false else _) = true at hr
      by_cases hguard : (decide (X < L) || !tailOK rts c n d X) = true
      · rw [if_pos hguard] at hr
        cases hr
      rw [if_neg hguard] at hr
      have hXL : L ≤ X := by
        by_contra hn
        exact hguard (by simp [show X < L by omega])
      have hTX : tailOK rts c n d X = true := by
        cases ht : tailOK rts c n d X
        · exact False.elim (hguard (by simp [ht]))
        · rfl
      have hne : (Q.filter (L ≤ ·)).Nonempty := by
        by_contra hn
        have he : Q.filter (L ≤ ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        have hb : below Q L = Q := by
          ext y
          rw [mem_below]
          constructor
          · exact And.left
          · intro hy
            refine ⟨hy, ?_⟩
            by_contra hyL
            have hym : y ∈ Q.filter (L ≤ ·) := mem_filter.mpr ⟨hy, by omega⟩
            rw [he] at hym
            exact notMem_empty y hym
        rw [hb] at hρ
        linarith
      let x := (Q.filter (L ≤ ·)).min' hne
      have hxF : x ∈ Q.filter (L ≤ ·) := Finset.min'_mem _ hne
      have hx : x ∈ Q := (mem_filter.mp hxF).1
      have hLx : L ≤ x := (mem_filter.mp hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y :=
        fun y hy hLy => Finset.min'_le _ y (mem_filter.mpr ⟨hy,hLy⟩)
      have hxX : x ≤ X := by
        by_contra hn
        have iX := i.advance hXL (fun y hy hLy => le_trans (by omega) (hmin y hy hLy))
        exact (not_le_of_gt hlo) (tail_closes h iX hTX)
      let Y := if seen then X else min X required
      have hxY : x ≤ Y := by
        cases hs : seen
        · have hpQ : required ∈ Q := by
            rcases hp with hz | hm
            · have hs' := i.hs.mpr (Or.inl hz)
              simp [hs] at hs'
            · exact hm
          have hreqL : L ≤ required := by
            by_contra hn
            have hs' := i.hs.mpr (Or.inr (mem_below.mpr ⟨hpQ, by omega⟩))
            simp [hs] at hs'
          have hxreq := hmin required hpQ hreqL
          simpa [Y,hs] using le_min hxX hxreq
        · simpa [Y,hs] using hxX
      obtain ⟨S, hScand, hSkids⟩ := next_candidate h i hx hLx hmin hxY (hban x hx) (hpass x hx)
      rw [allCandidates_eq] at hr
      have hnext := (List.all_eq_true.mp hr) _ hScand
      dsimp only at hnext
      have inext := i.step h hx hLx hmin hSkids rfl
      exact ih _ _ _ _ _ _ inext hnext


theorem runH_gap_global {Q : Finset ℕ} (h : Config Q)
    (hban : ∀ x ∈ Q, x ∉ [2,3,17,23,137,547])
    (hpass : ∀ x ∈ Q, primePass x = true)
    (hhi : rho Q ≤ (459:ℚ)/256) (hole : State → Bool)
    (hholes : ∀ rts c L n d seen, Inv Q 0 L rts c n d seen →
      hole ⟨rts,c,L,n,d,seen⟩ = false)
    {fuel : ℕ} (hr : runH 0 hole fuel [] 3 5 1 1 true = true) : rho Q ≤ limit := by
  by_contra hn
  exact runH_contradiction h (Or.inl rfl) hban hpass (lt_of_not_ge hn) hhi hole hholes
    fuel [] 3 5 1 1 true (init_global h) hr

end Seed17Search

namespace Seed17Forest

open Finset

lemma Config.of_dvd {Q : Finset ℕ} {a : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdvd : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p)) : Config Q := by
  have hsquarefree : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hQ p hp).1.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq
  have hcop : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → Nat.Coprime q (2 ^ a * 3 ^ 3) := by
    intro q hq hq2 hq3
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a
    · exact ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).pow_right 3
  have hP0 : (∏ p ∈ Q, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hQ p hp).1.ne_zero)
  have hN0 : (∏ p ∈ Q, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => Nat.succ_ne_zero p)
  have h3 : (∏ p ∈ Q, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hQ p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hQ p hp).1.factorization]
    simp [(hQ p hp).2.2]
  have hbudget : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 3 := by
    have hfac := (Nat.factorization_le_iff_dvd hN0
      (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hP0)).mpr hdvd 3
    rw [Nat.factorization_prod_apply (fun p hp => Nat.succ_ne_zero p)] at hfac
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity)) hP0,
      Nat.factorization_mul (by positivity) (by positivity)] at hfac
    rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] at hfac
    simpa [h3] using hfac
  refine ⟨fun p hp => (hQ p hp).1, fun p hp => (hQ p hp).2.1,
    fun p hp => (hQ p hp).2.2, ?_, ?_, hbudget⟩
  · intro x hx q hq hq2 hq3 hqx
    have hd : q ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p) :=
      (hqx.trans (dvd_prod_of_mem (fun x : ℕ => x + 1) hx)).trans hdvd
    have hdQ := (hcop q hq hq2 hq3).dvd_of_dvd_mul_left hd
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hdQ
    have he := (Nat.prime_dvd_prime_iff_eq hq (hQ p hp).1).mp hqp
    exact he ▸ hp
  · intro q hq hq2 hq3 hqq
    have hdQ := ((hcop q hq hq2 hq3).pow_left 2).dvd_of_dvd_mul_left (hqq.trans hdvd)
    rw [pow_two] at hdQ
    exact hq.ne_one (Nat.isUnit_iff.mp (hsquarefree q hdQ))

end Seed17Forest

namespace Seed17Forest

open Finset

lemma rho_mul_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    rho Q * ((∏ p ∈ Q, p : ℕ) : ℚ) = ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) := by
  unfold rho
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hQ p hp).ne_zero
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, one_div, inv_mul_cancel₀ hp0]

lemma window_rho {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hhi : 256 * (∏ p ∈ Q, (p + 1)) < 459 * (∏ p ∈ Q, p))
    (hlo : (2 ^ 90 - 1) * 459 * (∏ p ∈ Q, p) ≤
      2 ^ 90 * 256 * (∏ p ∈ Q, (p + 1))) :
    (459 : ℚ) / 256 - 1 / 2 ^ 80 < rho Q ∧ rho Q < (459 : ℚ) / 256 := by
  have hD : (0 : ℚ) < ((∏ p ∈ Q, p : ℕ) : ℚ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hQ p hp).pos)
  have he := rho_mul_prod Q hQ
  have hu : (256 : ℚ) * ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) <
      459 * ((∏ p ∈ Q, p : ℕ) : ℚ) := by exact_mod_cast hhi
  have hl : ((2 : ℚ) ^ 90 - 1) * 459 * ((∏ p ∈ Q, p : ℕ) : ℚ) ≤
      (2 : ℚ) ^ 90 * 256 * ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) := by
    have hh : (((2 ^ 90 - 1) * 459 * (∏ p ∈ Q, p) : ℕ) : ℚ) ≤
        ((2 ^ 90 * 256 * (∏ p ∈ Q, (p + 1)) : ℕ) : ℚ) := by
      exact_mod_cast hlo
    simpa only [Nat.cast_mul, Nat.cast_sub (by decide : 1 ≤ 2 ^ 90),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  rw [← he] at hu hl
  constructor
  · norm_num1 at hl ⊢
    nlinarith
  · nlinarith

end Seed17Forest

namespace Seed17Forest

open Finset

lemma user_data {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ))
    (hdvd : ∃ a : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p)) :
    Config Q ∧ (∀ p ∈ Q, p ∉ [2, 3, 17, 23, 137, 547]) := by
  obtain ⟨a, ha⟩ := hdvd
  constructor
  · apply Config.of_dvd (a := a) _ ha
    intro p hp
    have h := hQ p hp
    exact ⟨h.1, by omega, by omega⟩
  · intro p hp hb
    obtain ⟨_, hgt, hf⟩ := hQ p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | exact hf (by simp)

end Seed17Forest

namespace S17H1Good

open Finset Seed17Forest Seed17Search

def Pattern (Q : Finset ℕ) : Prop :=
  5 ∈ Q ∧ 7 ∈ Q ∧ 11 ∈ Q ∧ 13 ∈ Q ∧
    (19 ∈ Q ∨
      (29 ∉ Q ∧ 31 ∈ Q ∧ 43 ∈ Q ∧
        (47 ∈ Q ∨ (59 ∉ Q ∧ 61 ∈ Q ∧ 79 ∈ Q ∧ (103 ∉ Q ∨ 127 ∈ Q)))))

def has (p : ℕ) (s : State) : Bool := Nat.beq (s.d % p) 0

def lacks (p : ℕ) (s : State) : Bool :=
  Nat.blt p s.L && !(Nat.beq (s.d % p) 0)

def good (s : State) : Bool :=
  has 5 s && has 7 s && has 11 s && has 13 s &&
    (has 19 s ||
      (lacks 29 s && has 31 s && has 43 s &&
        (has 47 s ||
          (lacks 59 s && has 61 s && has 79 s && (lacks 103 s || has 127 s)))))

lemma has_mem {Q : Finset ℕ} (h : Config Q)
    {required L c n d p : ℕ} {rts : List ℕ} {seen : Bool}
    (i : Inv Q required L rts c n d seen) (hp : p.Prime)
    (hb : has p ⟨rts,c,L,n,d,seen⟩ = true) : p ∈ Q := by
  have hm : d % p = 0 := Nat.eq_of_beq_eq_true hb
  have hd : p ∣ ∏ q ∈ below Q L, q := by
    rw [← i.hd]
    exact Nat.dvd_of_mod_eq_zero hm
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  have he : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (h.prime q (mem_below.mp hq).1)).mp hpq
  exact he.symm ▸ (mem_below.mp hq).1

lemma lacks_not_mem {Q : Finset ℕ}
    {required L c n d p : ℕ} {rts : List ℕ} {seen : Bool}
    (i : Inv Q required L rts c n d seen)
    (hb : lacks p ⟨rts,c,L,n,d,seen⟩ = true) : p ∉ Q := by
  change (Nat.blt p L && !(Nat.beq (d % p) 0)) = true at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hpL, hne⟩ := hb
  have hlt : p < L := by simpa only [Nat.blt_eq] using hpL
  intro hpQ
  have hd : p ∣ d := by
    rw [i.hd]
    exact dvd_prod_of_mem (fun q : ℕ => q) (mem_below.mpr ⟨hpQ,hlt⟩)
  have hm : d % p = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [hm] at hne
  cases hne

lemma good_sound {Q : Finset ℕ} (h : Config Q)
    {required L c n d : ℕ} {rts : List ℕ} {seen : Bool}
    (i : Inv Q required L rts c n d seen)
    (hg : good ⟨rts,c,L,n,d,seen⟩ = true) : Pattern Q := by
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hg
  obtain ⟨h5,h7,h11,h13,hbranch⟩ := hg
  refine ⟨has_mem h i (by decide) h5, has_mem h i (by decide) h7,
    has_mem h i (by decide) h11, has_mem h i (by decide) h13, ?_⟩
  rcases hbranch with h19 | hbranch
  · exact Or.inl (has_mem h i (by decide) h19)
  · right
    obtain ⟨h29,h31,h43,hbranch⟩ := hbranch
    refine ⟨lacks_not_mem i h29, has_mem h i (by decide) h31,
      has_mem h i (by decide) h43, ?_⟩
    rcases hbranch with h47 | hbranch
    · exact Or.inl (has_mem h i (by decide) h47)
    · right
      obtain ⟨h59,h61,h79,hbranch⟩ := hbranch
      refine ⟨lacks_not_mem i h59, has_mem h i (by decide) h61,
        has_mem h i (by decide) h79, ?_⟩
      rcases hbranch with h103 | h127
      · exact Or.inl (lacks_not_mem i h103)
      · exact Or.inr (has_mem h i (by decide) h127)

lemma good_false_of_not_pattern {Q : Finset ℕ} (h : Config Q)
    (hn : ¬ Pattern Q) {required L c n d : ℕ} {rts : List ℕ} {seen : Bool}
    (i : Inv Q required L rts c n d seen) : good ⟨rts,c,L,n,d,seen⟩ = false := by
  cases hg : good ⟨rts,c,L,n,d,seen⟩ with
  | false => rfl
  | true => exact False.elim (hn (good_sound h i hg))

lemma of_window {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547} : Finset ℕ))
    (hdvd : ∃ a : ℕ, (∏ p ∈ Q, (p+1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p))
    (hhi : 256 * (∏ p ∈ Q, (p+1)) < 459 * (∏ p ∈ Q, p))
    (hlo : (2 ^ 90 - 1) * 459 * (∏ p ∈ Q, p) ≤
      2 ^ 90 * 256 * (∏ p ∈ Q, (p+1)))
    {fuel : ℕ} (hcheck : runH 0 good fuel [] 3 5 1 1 true = true) : Pattern Q := by
  obtain ⟨hc,hb⟩ := user_data hQ hdvd
  obtain ⟨hl,hu⟩ := window_rho (fun p hp => (hQ p hp).1) hhi hlo
  by_contra hn
  have hholes : ∀ rts c L n d seen, Inv Q 0 L rts c n d seen →
      good ⟨rts,c,L,n,d,seen⟩ = false := by
    intro rts c L n d seen i
    exact good_false_of_not_pattern hc hn i
  have hg := runH_gap_global hc hb
    (fun p hp => S17FilterData.primePass_true (hQ p hp).1) hu.le good hholes hcheck
  exact (not_le_of_gt hl) hg

end S17H1Good

namespace S17BoolCompute
open Seed17Search

def maxB (a b : Nat) : Nat := cond (Nat.ble a b) b a

def minB (a b : Nat) : Nat := cond (Nat.ble a b) a b

theorem ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq, decide_eq_true_eq]

theorem blt_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.blt_eq, decide_eq_true_eq]

theorem maxB_eq (a b : Nat) : maxB a b = max a b := by
  simp only [maxB, Bool.cond_eq_ite, Nat.ble_eq, Nat.max_def]

theorem minB_eq (a b : Nat) : minB a b = min a b := by
  simp only [minB, Bool.cond_eq_ite, Nat.ble_eq, Nat.min_def]

def numeratorB (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => maxB L (2*r-1) + 1)

def denominatorB (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => maxB L (2*r-1) - 1)

theorem numeratorB_eq (rts : List Nat) (L : Nat) : numeratorB rts L = numerator rts L := by
  simp only [numeratorB, numerator, maxB_eq]

theorem denominatorB_eq (rts : List Nat) (L : Nat) : denominatorB rts L = denominator rts L := by
  simp only [denominatorB, denominator, maxB_eq]

def tailOKB (rts : List Nat) (c n d L : Nat) : Bool :=
  force (2^(S17FastLog.fastLog L + 1)) fun P =>
  Nat.ble (n * P * numeratorB rts L * (L+1)^c * (256*2^80))
    (d * (P-4) * denominatorB rts L * (L-1)^c * (459*2^80-256))

theorem tailOKB_eq (rts : List Nat) (c n d L : Nat) :
    tailOKB rts c n d L = tailOK rts c n d L := by
  simp only [tailOKB, force_eq, numeratorB_eq, denominatorB_eq, ble_decide, tailOK]

def predictAuxB (k n d L : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, P =>
    force P fun P =>
    force ((459*2^80-256)*d*(P-4) - (256*2^80)*n*P) fun g =>
    cond (g == 0) (predictAuxB k n d L fuel (2*P))
      (force ((2*k*(459*2^80-256)*d*(P-4)+g-1)/g-1) fun raw =>
      force (maxB L (maxB (P/2) raw)) fun X =>
      cond (Nat.blt X P) (some X) (predictAuxB k n d L fuel (2*P)))

theorem predictAuxB_eq (k n d L fuel P : Nat) :
    predictAuxB k n d L fuel P = predictAux k n d L fuel P := by
  induction fuel generalizing P with
  | zero => rfl
  | succ fuel ih =>
    simp only [predictAuxB, predictAux, force_eq, maxB_eq, Bool.cond_eq_ite,
      Nat.blt_eq, ih]

def upperB (rts : List Nat) (c n d fuel L : Nat) : Option Nat :=
  force (L/2) fun L =>
  force ((459*2^80-256)*d - (256*2^80)*n) fun gap =>
  force (2^(Nat.log2 (maxB L (4*(459*2^80-256)*d/gap+1)) + 1)) fun P =>
  predictAuxB (rts.length+c) n d L fuel P

theorem upperB_eq (rts : List Nat) (c n d fuel L : Nat) :
    upperB rts c n d fuel L = upper rts c n d fuel L := by
  simp only [upperB, upper, force_eq, maxB_eq, predictAuxB_eq]

def allSubsetsB (bound : Nat) : List Nat → Nat → List Nat →
    (Nat × List Nat → Bool) → Bool
  | [], D, S, f => f (D,S)
  | r :: rs, D, S, f =>
    force D fun D =>
    allSubsetsB bound rs D S f &&
      cond (Nat.ble (2*D*r) (bound+1))
        (allSubsetsB bound rs (D*r) (r::S) f) true

theorem allSubsetsB_eq (bound : Nat) (rs : List Nat) (D : Nat) (S : List Nat)
    (f : Nat × List Nat → Bool) :
    allSubsetsB bound rs D S f = allSubsets bound rs D S f := by
  induction rs generalizing D S with
  | nil => rfl
  | cons r rs ih =>
    simp only [allSubsetsB, allSubsets, force_eq, Bool.cond_eq_ite, Nat.ble_eq, ih]

def allCandidatesB (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) : Bool :=
  allSubsetsB X rts 1 [] fun (D,S) =>
    (List.range (c+1)).all fun j =>
      force (3^j*D) fun m =>
      force (S17FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (S17FastLog.fastLog ((X+1)/m)+1-lo)).all fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        cond (Nat.blt 0 b && Nat.ble L q && Nat.ble q X &&
          !([2,3,17,23,137,547].contains q) && primePass q) (f (q,j,S)) true

theorem allCandidatesB_eq (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) :
    allCandidatesB rts c L X f = allCandidates rts c L X f := by
  simp only [allCandidatesB, allSubsetsB_eq, allCandidates, ble_decide,
    blt_decide, Bool.cond_eq_ite]

def runHB (required : Nat) (hole : State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, rts, c, L, n, d, seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    cond (hole ⟨rts,c,L,n,d,seen⟩) true
      (cond ((!seen && Nat.blt required L) || Nat.blt (459*d) (256*n)) true
        (cond (Nat.ble ((459*2^80-256)*d) ((256*2^80)*n)) false
          (cond (tailOKB rts c n d L) true
            (match upperB rts c n d 100 (2*L) with
            | none => false
            | some hi =>
              force hi fun X =>
              cond (Nat.blt X L || !tailOKB rts c n d X) false
                (force (cond seen X (minB X required)) fun X =>
                allCandidatesB rts c L X fun (q,j,S) =>
                  let rts' := q :: rts.filter (fun r => !S.contains r)
                  runHB required hole fuel rts' (c-j) (q+1) (n*(q+1)) (d*q)
                    (seen || q == required))))))

theorem runHB_eq_runH (required : Nat) (hole : State → Bool)
    (fuel : Nat) (rts : List Nat) (c L n d : Nat) (seen : Bool) :
    runHB required hole fuel rts c L n d seen = runH required hole fuel rts c L n d seen := by
  induction fuel generalizing rts c L n d seen with
  | zero => rfl
  | succ fuel ih =>
    simp only [runHB, runH, force_eq, forceList_eq, tailOKB_eq, upperB_eq,
      refineUpper, minB_eq, Bool.cond_eq_ite, ble_decide, blt_decide,
      decide_eq_true_eq, allCandidatesB_eq, ih]

end S17BoolCompute

namespace Seed17H1Data
open Seed17Search

def primesCode : ℕ := 391627360446723193321850379436271203355805976330988884049621432802327882997789432964550801125126744686289266639175362680729088646320694766990084238463017687372586344169002405714534999093420656843154009814003296898547461606534894062591971107480395632736303531987654155379258686192046003668131089283518525313049915137312068601850912270959185688944907690708575494645035715751298685668567177115670857593888575564975904660014443044098475492101501321987975029720575921563650222040432517069425549579452127813526301298302783695967835682869830653167227183544872493828031185249938368844525958809115134042661164392647638349176369605295967586138242477370255825107289629360323461209395764169198341643053668167697507610375581953134969033226163953072664781293216900481670362907067451738757850115811499202721685545537669237692376276090821760822179171976262835264593994846981489976053774338088130425496523952394042502274586116525011540488793722813524274381930689883405451766998687853526727640135112985628056147693073694708570278080730424028201481589124009114747462325539456450847014586536019646073413557986466872722261110260523853041434487166405509763911123820579618870409618460010944696649481093382146388744393055027005377676472121415253742937596899153211073924848848242501641834640212469423643366238541897055888997483663567568154245877106048926576639524234690918012241416479969922037131889724440368191398554596656991439994650545092580970608370885836634806150815251832866412944350578031765052033131560856495143111688721270075686512916352699368444701629619891001200664679958432117818143829275367057532122396183297601857893093701935051768776373659762693
def poolCode : ℕ := 230657208504220924073514156081314791443773166160561144113763884732303205315365534536884905716244179091872593974610979431578229543272904320406582913322530234965899272039200544152994440483144037378574362228993792084024243846888707106827341623101782572032861873604931912147931062024211879987648609890948803212888411039826350742336562813139630026007221525643646194968232224631171111062917665344818377443903798024070953159507435322006815774483038228244916680693373313253349540469036298640699943097682907459027796725202413550431046198184647184206417133355503066520874440411555073788032112546820092367343752534388373622198404949497142734692408846135323776889157514584669392258285335635352602708653912523203391562500211592258251740791796222350037525671901917446195248652991172845794857118361584981945501190466681201069050457608285252406080040682052705442554444411413368850718331077777763248508257971458061554290575995154035597880783506982994360362873830751844588372149630461377414661932971821482739734624372455178981559160689788751483751613891052429547811759249923303987756559800205452485917516100297236287806606574526317622726916358826230989838540326055774337327139506694805869183142265534341334797158129138071412244129323962883042742403153035115827636322326063555484030715067368374255246146058297745943962587151697119277141535823613410548509895369765500250722558238081843403425074086727141636210405046426285011466255315694090503756842662496647521128247389406989346698338945065999216948470748370433762874317310852214392076151511529917090953217892975862535629217945898410147558557950641264004263167382722889723473452927371225956370556827206631355001912357828719906915894563300517789304815597531670800489499004092643301388568078466798120954138605410528667025514120905898034746453725057414941104456231372000640122668668810662423987807695578715420924068757496122364133443123031318554647038774530055013922685420116013624110137724685201684573516867332976144760747124944262048204816326279406466262692830336147711072237916292610617056383620637459353748837748781005312166124730619376066910699584216310617679044398987418075734093069240656570232898585625792673145363825256618489431810610551057033817789056652140230503325761523689700592837878748635726573813191912849790677656899037705546076407364848729146626026126535729689304636853194992328564369721019423263552100383122252672968106791447121684367991748981508857279580998666636644411976898203365628138620718827591213854750083657427155042439895120780027530820708996669953015320397405507700315351075458424542158801188732743935135871721095765164370266963475285060876289759772675578557996945770253214386192892243869398966374595524915494627727129055981385455898954928736128594092698677668760574146794489805466230366967475302490922676038220789409217580218564429959455951500373294282728400938362607936949161526976891065058879258048499532295596649950912546723138340192343441261966067576590980831609688512660889482883005520328768438276878070431476862080217036511021130140008411854797534800873874070596503230433281133515529358874601296908913808270829494967920941779632395979781511409382491145924463778752895689628403648832973414486173575795694061365226007984210654441002972297200895772889876364585822449376068831366551496549532998253797872803880385977894177552246123370349446939421202620982008287785834754692147761292501990411409188503457764389989539027397615288059749739779655462743793086608121121145598587666050445804017285140366269037285712462763209875993545797272566759731211246049699993726780174615583632626406901723784885479775641093718759189879304514224554229569774909432584450178626833639080935965596424635015497028475208906930888683920350131257971518129814318462006745588191791866179720839168
def rowsCode : ℕ := 177993704203315851819010301596637924932253031382357827728118773647722098484177087386397525901541649867545476142594339416933136390013406323248519117796786009767807257735004947515582703769847398876697081017948006870499874529672594089961266367038364324471482723038283631832358674328223768058964162113689286095643813346951995113383872934478021789221531275614550070530006789495808028925600253748305161952827352463372311933424877575134764323552889649349630697602731186143823911956306228280146613243523292714351172912832953899718043491786230602341223824447026355258396129681127355866283192938096588104469457427164600765187823324797497921080955049761410268940979784515947619883445875949800037450790186579066315737728763945808813876785355025954217040630497681102625883401666988040978624120285851873636891109575555332924134601078374033762242176990890483451273603824213867724466318130688035070982903128174582750723348755782469059196709341593629418462042087254729080897053922855348088168055008798033426716688645971198454539761946400141877761852548691616816780555904155338087239223623091525898465651804895207030438193107889265065519747797209363702076379121291216766700106414897764989817439790293492947507723683950103600015234437088767037197611030463231968639847011036617113939423181208402461393763906525398005099656454267569858315917475350444042536431318180364228879080979263152596468675742644791890956312751023015003420579917123768033263982769284248988233155230994124173866370408260726761880415129647196497219224252994404058849221452591078653106730397098283719864966153670665032128321370845697252327735739991024054072112357437289488078042959130919592490090010840189275964938216564649467616063224715627747784580198668180589955060557362461268030740144846449368458377219947121229862231199564426842218849086417904230707712651594723010201896086682770355954720179552025792158315945917210968284443329272868161542940927608759222824316069133491779665942313990529585109829976494404542204638935501728887900269118462905402546634982390323916280117342208360047193302691021568909352914144069892079763357371864480671216964189138521791530381008702534011602691905774876062008810976878087989414225890388620357304624176752113422187046979770603183024761537798086928511151377754968052951586759524310638952442930868840801663479203207335904206450378022916207572022682781038020721105750358480607903156974026753602987993897455297386861312321321481852484665121987589097782713669351699194039398460365533437506102927067131469683022817139085779334936818632045366386649773452399594600886595302931067725892200597134927952817380174030347185471899423144437460220744105003562018990113090517845531401012886164825226548354195093218335135451728139464363966502454687400135188972997882206672586156350269005583869736774695424040287329570064322458881415835882034399761915706392990313056648190463957147731427785900959718882117635989203104420431451359552592366751092461179627054764423491394596200003597125380063531089417076307652490670684933935327670172885338343561181260505039612031766176785379545282564742001825138506106143074369512312594542867913319542130429273714510660357132382185626347933589944597157271196350132778016637025899670258899188067437748263322037162491788875630160138770649590648056406226993199267046406408484054043768446062299546828296961931682360242150582059994622944073922559217362418870602905406335614002592481878456572926620884381553022062015126033501943644586863533931796091647429536695145417799348445728986213914601922456132970043296770653037243217594594270717587175861547552296597916157746186462172931935174088540509249762025484
def childrenCode : ℕ := 2589753511974100247129346057500063443634964031647050561692739578336906854088682399679124084948527933493263323505074021904177717586959030650407686139487815215564118434842177261359606140828700283444992189860916456890424359126903555560623140779950108364308267862223145958763792789257008845886071407019298972848679029079641262230192972629933042748513428022575795467138074676199693790143368716631554841749402555985908746072134911695962713454462322491449711835132976989408365889150439901907699477709845867029669680063678342915640316902204345825837526248941393624357135139097492412865220962506754833679957647265384205448003470011282086405850968755184411419975525040203861225298561633832210176441276784200421321133246061136033548356960793111546820026180783872379264160600534545947310589789031899808929198673294940180669066880629307694721152142910940968822769951664962355441399867783183428575963745088767101112026712324957152175871718576628880121775604051761855197687223071649639235662097147655635441975127558363580594837229247312742452089239744533825120292288451647423214702762367046026695755743172864452988028153467243008

def bits (code offset mask : ℕ) : ℕ := Nat.land (Nat.shiftRight code offset) mask

def getX : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k+1, i+1 =>
    let r := bits poolCode (i*18) 262143
    bits primesCode ((r % 256)*30) 1073741823 :: getX k (r/256)

def row (i : ℕ) : ℕ := bits rowsCode (i*29) 536870911

def rowState (i : ℕ) : State :=
  let r := row i
  let xs := getX 64 (r % 1024)
  let roots := xs.filter (fun q => xs.all (fun p => (p+1) % q != 0))
  stateOf xs roots (bits r 10 3) true

def rowFuel (i : ℕ) : ℕ := bits (row i) 12 31

def children (i : ℕ) : List ℕ :=
  let r := row i
  let start := bits r 17 511
  (List.range (bits r 26 7)).map
    (fun j => bits childrenCode ((start+j)*9) 511)

def forceState {α : Type} (s : State) (f : State → α) : α :=
  forceList s.rts fun rs => force s.c fun c => force s.L fun l =>
  force s.n fun n => force s.d fun d => f ⟨rs,c,l,n,d,s.seen⟩

lemma forceState_eq {α : Type} (s : State) (f : State → α) : forceState s f = f s := by
  cases s
  simp only [forceState, forceList_eq, force_eq]

def forceStates {α : Type} : List State → (List State → α) → α
  | [], f => f []
  | s::ss, f => forceState s fun s => forceStates ss fun ss => f (s::ss)

lemma forceStates_eq {α : Type} (ss : List State) (f : List State → α) :
    forceStates ss f = f ss := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    rw [forceStates, forceState_eq]
    exact ih (fun xs => f (s::xs))

def rowCheck (i : ℕ) : Bool :=
  forceState (rowState i) fun s =>
  forceStates ((children i).map rowState) fun hs =>
  ((children i).all (fun j => Nat.blt j i) && Nat.ble (rowFuel i) 32) &&
    runH 0 (fun t => S17H1Good.good t || hole hs t) (rowFuel i) s.rts s.c s.L s.n s.d s.seen

def rowCheckB (i : ℕ) : Bool :=
  forceState (rowState i) fun s =>
  forceStates ((children i).map rowState) fun hs =>
  ((children i).all (fun j => Nat.blt j i) && Nat.ble (rowFuel i) 32) &&
    S17BoolCompute.runHB 0 (fun t => S17H1Good.good t || hole hs t) (rowFuel i) s.rts s.c s.L s.n s.d s.seen

theorem rowCheckB_eq (i : ℕ) : rowCheckB i = rowCheck i := by
  simp only [rowCheckB, rowCheck, S17BoolCompute.runHB_eq_runH]

end Seed17H1Data

namespace S17ChunkCore

variable {S : Type}

lemma cut_mono_one (step : S → Option (List (Option S))) (hole : S → Bool) :
    ∀ fuel s, cut step hole fuel s = true → cut step hole (fuel+1) s = true := by
  intro fuel
  induction fuel with
  | zero => intro s hs; simp [cut] at hs
  | succ fuel ih =>
    intro s hs
    rw [cut] at hs ⊢
    by_cases hh : hole s = true
    · simp only [if_pos hh]
    · rw [if_neg hh] at hs ⊢
      exact eval_mono ih hs

lemma cut_mono (step : S → Option (List (Option S))) (hole : S → Bool)
    {f g : Nat} (hfg : f ≤ g) {s : S} (hs : cut step hole f s = true) :
    cut step hole g s = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfg
  clear hfg
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    simpa only [Nat.add_assoc] using cut_mono_one step hole (f+k) s ih

lemma cut_cut_extend (step : S → Option (List (Option S))) (good hole : S → Bool)
    (F : Nat) (hholes : ∀ s, hole s = true → cut step good F s = true) :
    ∀ fuel s, cut step (fun s => good s || hole s) fuel s = true →
      cut step good (fuel+F) s = true := by
  intro fuel
  induction fuel with
  | zero => intro s hs; simp [cut] at hs
  | succ fuel ih =>
    intro s hs
    by_cases hg : good s = true
    · rw [show fuel+1+F = (fuel+F)+1 by omega, cut, if_pos hg]
    · by_cases hh : hole s = true
      · exact cut_mono step good (by omega) (hholes s hh)
      · have hboth : (good s || hole s) ≠ true := by
          intro hb
          rcases Bool.or_eq_true_iff.mp hb with hb | hb
          · exact hg hb
          · exact hh hb
        rw [cut, if_neg hboth] at hs
        rw [show fuel+1+F = (fuel+F)+1 by omega, cut, if_neg hg]
        exact eval_mono ih hs

end S17ChunkCore

namespace Seed17Search

lemma cut_cut_extend_list (step : State → Option (List (Option State)))
    (good : State → Bool) (holes : List State) (F : Nat)
    (hholes : ∀ s ∈ holes, S17ChunkCore.cut step good F s = true)
    (fuel : Nat) (s : State)
    (hc : S17ChunkCore.cut step (fun s => good s || hole holes s) fuel s = true) :
    S17ChunkCore.cut step good (fuel+F) s = true := by
  exact S17ChunkCore.cut_cut_extend step good (hole holes) F
    (fun t ht => hholes t ((hole_iff holes t).mp ht)) fuel s hc

end Seed17Search

namespace Seed17H1Cert
open Seed17Search Seed17H1Data

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check0 : ∀ i : ℕ, i < 28 → rowCheck (0+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check28 : ∀ i : ℕ, i < 28 → rowCheck (28+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check56 : ∀ i : ℕ, i < 28 → rowCheck (56+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check84 : ∀ i : ℕ, i < 28 → rowCheck (84+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check112 : ∀ i : ℕ, i < 28 → rowCheck (112+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check140 : ∀ i : ℕ, i < 28 → rowCheck (140+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check168 : ∀ i : ℕ, i < 28 → rowCheck (168+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check196 : ∀ i : ℕ, i < 28 → rowCheck (196+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check224 : ∀ i : ℕ, i < 28 → rowCheck (224+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check252 : ∀ i : ℕ, i < 28 → rowCheck (252+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check280 : ∀ i : ℕ, i < 28 → rowCheck (280+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check308 : ∀ i : ℕ, i < 28 → rowCheck (308+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check336 : ∀ i : ℕ, i < 28 → rowCheck (336+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check364 : ∀ i : ℕ, i < 28 → rowCheck (364+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check392 : ∀ i : ℕ, i < 20 → rowCheck (392+i) = true := by
  intro i hi
  rw [← Seed17H1Data.rowCheckB_eq]
  interval_cases i <;> decide +kernel

theorem rows_checked : ∀ i : ℕ, i < 412 → rowCheck i = true := by
  intro i hi
  by_cases h0 : i < 28
  · have hh := check0 (i-0) (by omega)
    have he : 0+(i-0) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h28 : i < 56
  · have hh := check28 (i-28) (by omega)
    have he : 28+(i-28) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h56 : i < 84
  · have hh := check56 (i-56) (by omega)
    have he : 56+(i-56) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h84 : i < 112
  · have hh := check84 (i-84) (by omega)
    have he : 84+(i-84) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h112 : i < 140
  · have hh := check112 (i-112) (by omega)
    have he : 112+(i-112) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h140 : i < 168
  · have hh := check140 (i-140) (by omega)
    have he : 140+(i-140) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h168 : i < 196
  · have hh := check168 (i-168) (by omega)
    have he : 168+(i-168) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h196 : i < 224
  · have hh := check196 (i-196) (by omega)
    have he : 196+(i-196) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h224 : i < 252
  · have hh := check224 (i-224) (by omega)
    have he : 224+(i-224) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h252 : i < 280
  · have hh := check252 (i-252) (by omega)
    have he : 252+(i-252) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h280 : i < 308
  · have hh := check280 (i-280) (by omega)
    have he : 280+(i-280) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h308 : i < 336
  · have hh := check308 (i-308) (by omega)
    have he : 308+(i-308) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h336 : i < 364
  · have hh := check336 (i-336) (by omega)
    have he : 336+(i-336) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  by_cases h364 : i < 392
  · have hh := check364 (i-364) (by omega)
    have he : 364+(i-364) = i := by omega
    exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
  have hh := check392 (i-392) (by omega)
  have he : 392+(i-392) = i := by omega
  exact Eq.mp (congrArg (fun k : ℕ => rowCheck k = true) he) hh
theorem rows_sound : ∀ i : ℕ, i < 412 →
    S17ChunkCore.cut (oneStep 0) S17H1Good.good ((i+1)*32) (rowState i) = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hc := rows_checked i hi
    simp only [rowCheck, forceState_eq, forceStates_eq, Bool.and_eq_true] at hc
    have hh : ∀ s ∈ (children i).map rowState,
        S17ChunkCore.cut (oneStep 0) S17H1Good.good (i*32) s = true := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      have hjlt : j < i := by
        have ht := List.all_eq_true.mp hc.1.1 j hj
        simpa only [Nat.blt_eq] using ht
      exact S17ChunkCore.cut_mono (oneStep 0) S17H1Good.good (by omega)
        (ih j hjlt (lt_trans hjlt hi))
    have hhcheck : S17ChunkCore.cut (oneStep 0) (fun t => S17H1Good.good t || hole ((children i).map rowState) t)
        (rowFuel i) (rowState i) = true := by
      exact (cut_eq_runH 0
        (fun t => S17H1Good.good t || hole ((children i).map rowState) t)
        (rowFuel i) (rowState i)).trans hc.2
    have hdone := cut_cut_extend_list (oneStep 0) S17H1Good.good ((children i).map rowState) (i*32) hh
      (rowFuel i) (rowState i) hhcheck
    have hfu := Nat.le_of_ble_eq_true hc.1.2
    exact S17ChunkCore.cut_mono (oneStep 0) S17H1Good.good (by omega) hdone

set_option maxRecDepth 8000 in
theorem h1_root_run : runH 0 S17H1Good.good 13184 [] 3 5 1 1 true = true := by
  have h := rows_sound 411 (by decide)
  have hs : rowState 411 = ⟨[],3,5,1,1,true⟩ := by
    apply (eqState_iff _ _).mp
    decide +kernel
  have hf : (411+1)*32 = 13184 := by decide
  have hstate := Eq.mp
    (congrArg (fun s : State =>
      S17ChunkCore.cut (oneStep 0) S17H1Good.good ((411+1)*32) s = true) hs) h
  have hfuel := Eq.mp
    (congrArg (fun f : ℕ =>
      S17ChunkCore.cut (oneStep 0) S17H1Good.good f ⟨[],3,5,1,1,true⟩ = true) hf) hstate
  exact (cut_eq_runH 0 S17H1Good.good 13184 ⟨[],3,5,1,1,true⟩).symm.trans hfuel

end Seed17H1Cert

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro U _ allowed hdvd hi lo
  exact S17H1Good.of_window allowed hdvd hi lo Seed17H1Cert.h1_root_run
