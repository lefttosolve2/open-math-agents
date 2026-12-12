import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-
# The branch with 47, 1951 and 16381

We use the split of @PastaPastaPasta. The shift of 1951 forces 61,
which forces 31. The shift of 16381 forces 8191. Removing these six
primes leaves only 5, 7, 11, 47, 1951 and 16381 as possible factors
greater than three outside the remaining set. At most one more factor
of three may occur in the shifts.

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
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487].contains p)) &&
  screen 16928623899408041434766329408630272280618507370875147705657618621599539439777346285774631282574871480874339167814050551559460177428554386417585138248973815467290906719912870161358834360843346754179128040768687828800456616132170058624787039218078864183304904209705233401799816156614932812901966549657403797052487638126851670470632889700396143429638654131310188965480695839916714093646608927580202505338113057526611337044248356726797151150155648726317436628667617889940109535538518807150153918877384224222276347434444167545452743703534811683891241203640905203995430347000441442613315509573972521054533078353512622555718008590339132161948770084346686912196689465788061820616761968345192011010845751280639883366861904230690001494697883229438927847516786062578553069928583281460517064386829822521856405712461618522862943402075917688581238478876930207758298672048050557950215068649007614287182635357901232141373404249882712460565319825809136941385308977764966327360351047471261199477926424390145228846207857793200412084617783958080987279837050680248460834734872632347258491427328437835849196458192838562647696357542414311822379536146558374585909273685976841425624124842078816161118408301724319785262367215950581966782906961158549455364291850904568586781211958230118762144067557886661858374541072186090525407779404793756114486710102270394230664347834122744296772211163946255509817824060125553374225660489061030825282905079529634341385993673252473534620029416101473064710000260118191666253061404065912335902324298277703551015120033200070346508472629393014813593439622709392742755962225640075254247822325778882475144815478023608026714785884375626357073571296965866512514093714361799028273081699035908582721656902643534554093861989701454046369450425588893894394732997494614322128824918372112181460026978579799404809129543968264445026604770655892431105626581957654336585116554974053105079375397458227874815256723050708934552290949428613001834294417816971849411211232011715132805574361916776609880734658332965173031843798371206627864127788042865198325287730004792148905693957130609378627800041338559094948883308032533928155490768090083750115909035263493564236055515092235093839150817215096438970735813714209828109233842121768029518392810361108888110958670133782318688262869559307986509255776617813720322231363688163725822950325022837152717329013368551524188719644326177672980587956184008351168312475532286516448237779137844083088943050292652393093439359589494361451677287385614173409591660723989810696498149072659189641461686890197596290597547203494500275087753152168827691919682758804832587132170059367462716651573153157712183154392102598196299549183569653109239680557813656804747996446149711427882642938069034101853497190463720831941837706396520525387001932943349712095922653148464417373548872075596714529593838404320562566152033681670032080226587257326537732380859829629993709653031091015429475122066299897960745787466204964325197321379224760233900129745937680504825955209384052153437970466751228935792424087589223887054729980417730749074659247882464562035438050283135315811869878116035184310028384619892721091121322457105739318044374297691992184304760787963955222103840027642432626999259069920871294886362328531572074802033251927513248163799276021079968742830558743455548355497408501001744874386384616023467265373959437881089161782612120480542797120397108068536682385981520630533344633995588703359644628591240789591018796639289108167907835373132883539108414722289144791708886034925989499622695976358802051779344402593832995255071268322961025995397060037317062716737076634607730337107418993853422864956660144082985709342958863722737323084671909446235129314833192800872050803446073038608028629830969517939823735162691932592362714863562006230414395049389534496671123152722684185425192274948059567221878925671394423312566027782709164279175934501273525028041960695478932392025436688120930764080592484729399586353832298572977006613026162752819561568923404164777190995671550018960339591497166787363239664517804977778574198856382016464865409498861644616697860282718268408103866935258882726881746784459867251602599259146476501909019132575980348328817685981657055180014343619034632016315104170652629459723899397773634427120559110067401897171487445365947899058758862752183903986620937798277824795732153544138619224676793505620415249009897619203941663906534658557077651181455047106496510202517132146461018414626465614814397137519558889762405178891344692273780895847014746370672196063773363730687882274368570266555746101999971748609145409796610169691585543161524776873186377362675232041143865173781781538364834207296116877916013152527339158877887695899769247801178138771905314106911417957833521233005568834077781428379807079851475895215866729798670274859400416824073696408832650173999859619253463799077411663295115536294924930704097416104601905603555344688693774551800617946301184757001356796780973275149957454691788564782248676769663640479386671682757560071030207831427713450343877126270315597383901670173289264769661262437333583868854960720639351388195921782423519304104699025606052302171035425001505697833473122339513957546749192183751286004794161306393782642191465809096295554197408754746396610880736944525962027928008279736781011252437954273429255918233333982208354082378306517194278348310104930951249507103211313815055358699434115948686327790399294619057199893239872680585514004792590115735818983974097863939626749855123815525289042604252571478576368342905315728749404242791969438591692211030066666910918991455770403477271953672933429526317642231965845553160731634936151484861108914351118403316483717634692891671576751090664844331325988668595706641304393001566593905388597007898926700091538584414630394423724884976757983435964164070737838095599205148708480812277832614303294723399582775125725789776577282202334592449269985340658127298270218827919713962078013027875464204600398468707967415196709339942090549054115294321000098177589137264740976742680708695084745395091075868114798673773789287859968523832577671731373681581430084810844699786540077944031331281468435067520436784207265901496458284522283 p &&
  screen 3484562903010294091350757947895662566802084704047014383087908251463576891695535 p &&
  screen 21311655974765 p &&
  screen 5122133813 p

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

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487] : List ℕ).contains p = false := by simpa using out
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
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ))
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
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ))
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ)) :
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
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ))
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
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ))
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
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,31,47,61,1951,8191,16381,37,103,487} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 44 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 44 s out pass
private def e0 : Entry := (11184128,17709377523697089918931892937784077287694982687134153473603967122110574600985,386665098963455342401788657562248164891839953019743676916592354074027901970937127705,0,[11184127,1048573,783487,249727,131071,9661,6007,13,16381])
private def e1 : Entry := (783488,35901923281417038112641790954220882304228577808095188236223644595,32971158942018746538226786258542604346339201223086825917577351785874355,0,[783487,524287,249727,131071,9661,6007,127,43,13,16381])
private def e2 : Entry := (131072,2660334918578939484814896879772907642567754723405,321416249293498623908232820199751882431074956371243085,0,[131071,9661,6121,6007,127,43,13,1951,16381])
private def e3 : Entry := (4194272,274107862012584374555149251351614067521045805649969131129676339631600832309708410977576079342753113095,622661379896549032194241877287624418829620283508260664377634843643231408134997344978315531756134956607300615,0,[4194271,2795521,2473453,1048573,391711,751,13,1951,16381])
private def e4 : Entry := (3995648,91358298858508737733307588509394828870375325260791466115136324102493837965791549491754526403235,179174182163278957790827970369440421682966929040298231964983813940015685266814674407853990627479480995,0,[3995647,2795521,1236727,783421,524287,131071,751,13,16381])
private def e5 : Entry := (33548288,229860754288014534257089078937056209857966847456175024398956991477574423944615906550232239660160091901553286630775431984975,3611520104386183357099280869029252603767691948247343431360640113435917218642240009408238180948778843697466198708542517353840473935,0,[33548287,16777183,6267367,6152191,4194271,2473453,1397761,13,1951])
private def e6 : Entry := (4194272,149533082065393222869886300019659393984742204136173182885882429466606693648912815767788750474915973945,664925244787149186952908910781914995178479991151350583598288615567977010719865501826637831422568208651356985,0,[4194271,3995647,2473453,1397761,783421,524287,751,13,16381])
private def e7 : Entry := (196870112,778807468161651670677399514678166262119712168236890147283113682535315141348878704506754588384890061665580919379226521528465,56501928385965701865497916776204731731697996554340188874078255710774347898666516702848940400210286067781963067204526216522881853585,0,[196870111,67108351,6267367,2795521,2473453,524287,13,1951,16381])
private def e8 : Entry := (49217528,2830329848170861053083433750217659777720814768272111707406528404798024126738770750731931613156168278199763278824455,210487691483294510839995910168008025911137299097841060905508920124777935658770697277301617551070971856602098276374632793095,0,[49217527,6267367,2795521,2473453,524287,131071,13,1951,16381])
private def e9 : Entry := (67108352,5413764976289134782930596510033901601419446016188432597594528297404593914902101287957368098619588409895483964056975,287001049062067638421242708479017069948713527948080391309772033961896571992416445088756720415575353984444916918874121102735,0,[67108351,6267367,6152191,2795521,2473453,524287,13,1951,16381])
private def e10 : Entry := (6152192,131917088415990871017984795808873604741551909855342678459409614195594122373772079209212294850716088295,682372930625553564353253595414649177920073054317857889450741107649012260775647538727914070912820248523028455,0,[6152191,2795521,2473453,783421,524287,131071,13,1951,16381])
private def e11 : Entry := (5591042,109767995934558817458960568263071468266610844592033902417979127845865177386064980225102585533594859545,620132735218660413175595383069335063616754286348777287976358505977958285023878028262915669385180894923847705,0,[5591041,2473453,783421,524287,131071,751,13,1951,16381])
private def e12 : Entry := (4194272,79072403666894693372796623654346054988935603883463328966741717227639062407902021282468569496775,166412409501427224915741783691581111939688363649579300573421179490574870783096079765464224297734061255,0,[4194271,2473453,1397761,783421,524287,751,13,1951,16381])
private def e13 : Entry := (2795522,39470894558374861550430771711310944444339419519395484347198585671797104139191123557176707328025,110915433318886485213682994467279897181357512196526065177550746985750647334526437610261786559100692505,0,[2795521,2473453,783421,524287,131071,751,13,1951,16381])
private def e14 : Entry := (2795522,34087247946144759592323197173345765668525763300470230317513890102507784045003741924207965,44842345223008678642239409629889833031538303819205808712577415857811184338059561920223180533085,0,[2795521,1236727,783421,524287,131071,751,13,1951,16381])
private def e15 : Entry := (1397762,17931545794929736322972175921645861351698799884799199287827220486268803017421464925,16040782817588806752744626003485515949097969151083396873991436965707352703864346545857885,0,[1397761,1236727,783421,524287,131071,751,13,1951,16381])
private def e16 : Entry := (33554168,5104960346005826596004472366490812603671895669520161211922897190284044486261842179704711593318850917056015583724575,206315108287438415136225517698660712811138491833595907952811544595457651140246962597331679648435856994292108126923040277535,0,[33554167,6267367,6152191,2795521,1048573,154591,13,1951,16381])
private def e17 : Entry := (33554168,1580535246320832622671510343843534901880877528060945608148210989583570060479024302373120595200542354386602179193825,187496816882718362287786165075082631604951888606806891853064284107325689545207149454096583073131257193611827479683241634785,0,[33554167,6267367,5591041,1048573,154591,751,13,1951,16381])
private def e18 : Entry := (5591042,176345371021547147924904247938683064960049279270995041440943191270607205440727479497044078961831937025,891584091751767920826247608558037156329978643469896320020660785498258215563302552432820127613044528763864065,0,[5591041,4194271,1048573,783421,154591,751,13,1951,16381])
private def e19 : Entry := (3995648,55417695103358947979541809299518395178811199282942331438485943300843145251520209728447733907425,151914860525803921647705481787165034227742809597083784850026701717132452956294852128130688918595649505,0,[3995647,2795521,1048573,783421,154591,131071,751,13,16381])
private def e20 : Entry := (4194272,60062495327671740092140841793023216086038484806394989528485489231766997918155739915669003449345,159466562980269313143339068441465043152067502897921213602379375414749814133593824912537777421600830465,0,[4194271,2795521,1048573,783421,154591,751,13,1951,16381])
private def e21 : Entry := (33554168,80726237772302280715137843642405422300629945148755477578410664609372613586683913167953469686123095053345788236657209499625,8753196125061960052547807455933415925438091946843253543004511324970479220892753217171049322111824849803065206542152523953436745705,0,[33554167,33548287,6267367,6152191,3995647,1236727,1048573,5503,127,13])
private def e22 : Entry := (33554168,10183517950369621721473283031010055200860484104740462748265196196733312792898190340170928326566184500798430857132055,260913355279867495247903639787432840473735423416499731953661637775141223183548931042918803040877313640576200106495825672215,0,[33554167,6267367,6152191,3995647,1236727,1048573,5503,127,13,16381])
private def e23 : Entry := (514478222,18039928871433490754614637238644670464401105080620578751464298398881622172230209690196336519773865587886683325671116213844666402479591246660829045495,5978052026392521652169912775296603478823814795593330557204151260683486553381838873937409182784684769742288673111625205477137640085012277363281676138160972535,0,[514478221,255721471,200555743,33554167,33548287,1048573,5503,751,127])
private def e24 : Entry := (200555744,2253808474591807672232824362024210998435118530826491529508121782889457917306064317500155737266942577905839087007110380266155,176639774446087625403243723011133063135552499641852662620822081445623316529761286115960707758276206320484127030128570574207176549035,0,[200555743,33554167,33548287,2473453,1048573,5503,751,127,13,1951])
private def e25 : Entry := (98435054,1759077801197204432987544553066369889133956411580973426407145670143459269109652834382196432921805062751942556320413757072385,124852516488108875219945901802720622797420789926274713532233976265681922032984530585739202833984695326840727711610525404043778581505,0,[98435053,33554167,2473453,1048573,783421,5503,127,13,1951,16381])
private def e26 : Entry := (196870112,1647421908814955251387913585838253894445025165226705303322830322108575029770664113477173598217416902932639391302901816536675,170207176894312165298758240731711601453519495353421988233755246717691808620497404711406284521025791042290413474461186257886696091235,0,[196870111,33554167,33548287,2473453,1048573,783421,5503,127,13,1951])
private def e27 : Entry := (33548288,1148170139019897394166778730768396198637910035173972676544348901752967753441213288882850832366939837047149995,25766273987729077091639047576215041140726938962101082476945848774435751431532789359468243494637261085932511998154155,0,[33548287,6152191,4194271,2473453,1048573,783421,5503,127,13,1951])
private def e28 : Entry := (6267368,60524279895386356885179917020471468264864994110181337869725520782852559513243227486904422837551874125,782413954214746653889474445917290339543924239792693326557988305252123737656108938742272840391062109093347405,0,[6267367,4194271,2473453,1048573,5503,751,127,13,1951,16381])
private def e29 : Entry := (3995648,26765873585619423091070291664642142069120483596768006252013647144652213906423949334453877079115,118927444311744987650445457947558571034820873986708314021048141361040870728543313400255106363242183755,0,[3995647,2473453,1048573,783421,131071,5503,751,127,13,16381])
private def e30 : Entry := (4194272,29575990910599983980682390702722216117810187488117511300744756531262083230354951342701123939755,124839339105998843515861516633267261920982805026846732696200542468970420538020023199897634906502540715,0,[4194271,2473453,1048573,783421,5503,751,127,13,1951,16381])
private def e31 : Entry := (4194272,23614585494653989293298602577352171244421498909519811111078021421405155476368350132274348644265,115542152015983539821518916821203871490917403103796111057933586466152026460741612656596289081218127785,0,[4194271,2289247,1236727,1048573,783421,751,127,1951,16381])
private def e32 : Entry := (1397762,2761769882783846582379600391378371471898248239320038720042702928461471151325348616409065,16819931761387547863145690722352817915293504806658970710351823033442655946749149450629840048105,0,[1397761,1236727,1048573,783421,131071,751,13,1951,16381])
private def e33 : Entry := (2289248,12198111601753035725037621128815142811724214371059592785882949412400901664177223722957175,27547612449453919363226390669845575426794645149013049242152828576444399148443582366660687657335,0,[2289247,1236727,1048573,783421,131071,751,127,1951,16381])
private def e34 : Entry := (3995648,30260283648480661681061211612975417470304414853400734495287019246581409520868680102321175,48081546045849663466597286444318356174473852540035454088292011758881559798606770939352842509335,0,[3995647,1236727,1048573,783421,131071,5503,751,127,13,16381])
private def e35 : Entry := (1397762,13230176197877256869493567576818043420472993899509238443761116079953673165737979935,13600359466064497551315440450764653731416476560032222722033094638867475155591451832643615,0,[1397761,1048573,783421,154591,131071,751,13,1951,16381])
private def e36 : Entry := (1048574,16426458788742357698559101236740171228071864364422260754813919946866203116575,9730103691592838511959798886050371795619191378234349593409098292817924634892125215,0,[1048573,783421,154591,131071,5503,751,127,13,1951,16381])
private def e37 : Entry := (2473454,97514821557822146859423403253485033368352944857850549540745809602726028513045956820735,21743620404349343967901434481767454853190132916202631790744273434252741036440727523711861686015,0,[2473453,1048573,572311,391711,131071,751,127,1951,16381])
private def e38 : Entry := (1048574,8653151526029778282860669598339843605036133928481656178143197290364827824125,7108113484115423254697314037119727876483544654622072742693334047799228340470509565,0,[1048573,572311,391711,154591,131071,751,127,1951,16381])
private def e39 : Entry := (783422,4750876003904973636957612743101856589621525084382336647216112115628832154685,5310689264208776119181234363534417091344727583934240963818021685720421244605523005,0,[783421,572311,524287,154591,131071,751,127,1951,16381])
private def e40 : Entry := (1048574,36821122934548715909707885170765608559687984633321986531527273253286795,12420018982887666416856069579511363360976015932984116577688239519770244395915,0,[1048573,391711,154591,131071,5503,751,127,13,1951,16381])
private def e41 : Entry := (524288,46411421545573413305746642263145875925970198785744688005622055975,11844687001179380373952094493670315143510290588241463949279868468642855,0,[524287,391711,154591,131071,5503,751,127,13,1951,16381])
private def e42 : Entry := (16777184,1090234459915856218313883066280892140116917390224606791742491319231196490194082132215352716070943081875,13977808433341590845440320955447311856219042493445753839367599732269627934534039686162012927009276266876388755,0,[16777183,6152191,4194271,2473453,1397761,249727,12241,13,16381])
private def e43 : Entry := (100278272,464154388635349050424733404089427304099866506269370235422440415156208628840048570663742696250277241645,55684349556498108431297741592302121931382889129985848960033756320499533237578427743943567811823417081635152685,0,[100278271,6152191,2795521,2473453,524287,249727,131071,13,16381])
private def e44 : Entry := (6152192,10166236711527710015787525092561224483714178663557622155274663055410095224696018544617452616915,555298261539612190075532331349252341331083472011457486737418481422555971647919894270450353215836929235,0,[6152191,2795521,2473453,524287,249727,131071,12241,13,16381])
private def e45 : Entry := (2473454,17388931585511273030979093396384669339637153021541262126190574824282176778890812205,32287449860364633740223294891841362728335126094062834406889481607966910979258746294147885,0,[2473453,1397761,524287,249727,131071,12241,751,13,16381])
private def e46 : Entry := (1397762,12307698072291237817654846792642201774219290369546190108435490748398625794625,13053593442189778314050558022263355207612647620174239982279623509307397787327572545,0,[1397761,1236727,524287,249727,131071,12241,751,13,16381])
private def e47 : Entry := (33554168,248778422149732816425723911669222070664646418631582340749424052025280523057352730996158050082671898845,26788625392887542368918648891324310988600057195353127348845817572743865184566801825778378636850783717545816285,0,[33554167,6152191,2795521,1048573,249727,154591,12241,13,16381])
private def e48 : Entry := (2045763584,218183544079351268921966626849817188426453768712694303625018838775265180000148915879594045820829232113023774641450363775,251202917363891389390209042492966985982535055201464257820092886911920700065360048886513905785022508819524195462362325910782454655,0,[2045763583,1073733343,33548287,2473453,1048573,12241,5503,751,127,13])
private def e49 : Entry := (1574961152,297862672873626982062170312465183944884377075895740227559051616048528319676667000078856235787849219649757497185,180111996986640096619695309378813509797744035926004599466909642264842950508749760359784845479605340260025230017156859745,0,[1574961151,33554167,33548287,2473453,1048573,249727,12241,5503,127,13])
private def e50 : Entry := (1073733344,166673857089620507065307153570234440735395168010143059752985795688748165905332492994132030211549024433935758465,122791763159414588811853457698864016772623845852018110647975537314040016355770689699736387273945578304648213821666374785,0,[1073733343,33548287,2473453,1048573,249727,12241,5503,751,127,13])
private def e51 : Entry := (33554168,261734911132477460222763935106628210358555979969884607451918989218930474366926000811040806371820845215,114359644282197343304308151394404464137632583374118159100490499822394000440173244857253526934522679067672590495,0,[33554167,33548287,2473453,1048573,249727,12241,5503,751,127,13])
private def e52 : Entry := (4194272,6288395827992732099525510020445290399204528180683137856529224268806901572835519755269735,101591175244546350737971275226649944976780113758787856374377663705446147377248106800188927063655,0,[4194271,2473453,1048573,249727,12241,5503,751,127,13,16381])
private def e53 : Entry := (1566848,1018623904144876938762011119125518816089103551939119302159482865120058933194647875,15343428885586414447732744886649801470109720555540734162607255163056390377582097616464195,0,[1566847,1236727,1048573,249727,131071,5503,751,127,13,16381])
private def e54 : Entry := (1397762,8829407811004487075420885541437281640185480361627897730871710127967019839595,11067637107023023202452065635405997572715738196893059940422495556436453655537102955,0,[1397761,1048573,249727,154591,131071,12241,751,13,16381])
private def e55 : Entry := (1048574,11981672288348662358309650984567060391399766679689658820152782419104875,7918118410102315919854728838053141826618240312108479160902683331725848450155,0,[1048573,249727,154591,131071,12241,5503,751,127,13,16381])
private def e56 : Entry := (524288,18628156005059031233720702368452555074991964013087487665848635015,7551327766500106258557800780730709093804856993369540471576784193113735,0,[524287,249727,154591,131071,12241,5503,751,127,13,16381])
private def e57 : Entry := (67108352,1292749041610473798646200017729325673019065673175962591610533544994919545479509325,1184086065586225233899222788558193154009250277143730049492610514620017918245462310864172365,0,[67108351,2473453,524287,190753,12241,5503,13,1951,16381])
private def e58 : Entry := (33554168,5934604789156090328103794332121786368887656563659035276793407939650836140181673725,851198438616985987422057584298868366155469341519823511990519218507485383658110634309965565,0,[33554167,1048573,190753,154591,12241,5503,13,1951,16381])
private def e59 : Entry := (1048574,1664441034059432880761762047103168828430492919283465907919015075918005,6048224024964249234804602986642016933903459354637779356576059271030768677045,0,[1048573,190753,154591,131071,12241,5503,13,1951,16381])
private def e60 : Entry := (190754,34503745080452689313071981904118169599504783654632298822375,11001707871852573044449176283446551466442535259117142069662104295,0,[190753,154591,131071,12241,5503,13,1951,16381])
private def e61 : Entry := (249728,63002010665960037301729475120819719380001345169309920473465,14403042162975824803128440683691773959310181243039671919343382905,0,[249727,154591,131071,12241,5503,751,127,13,16381])
private def e62 : Entry := (3995648,141481042587719998825799499843967070957665143882457876987151899445301329753447915955,313586621674938674011339732832386392236714913469839356524868081136549568746051705916416435,0,[3995647,2795521,1048573,131071,97927,4831,751,13,16381])
private def e63 : Entry := (572312,10753776631400976228295716054942197424854205087149273483857659015,10962463444092892834889295054327623611452817247215788299116907530060935,0,[572311,524287,131071,97927,4831,751,127,1951,16381])
private def e64 : Entry := (524288,52259096375232545266932274643052456098578069743625768033425,19154731333301112218512827910572439829835207163964677070887869585,0,[524287,131071,97927,5503,4831,751,127,13,1951,16381])
private def e65 : Entry := (154592,249769819284468439344176374831789727282225051125427535,43090801212976575684846914738773198527613834727665768607055,0,[154591,97927,5503,751,127,13,1951,16381])
private def e66 : Entry := (97928,3418744205024019652528322669527136895160498150545,278740684858604806779482083295749419614426678963625105,0,[97927,5503,4831,751,127,13,1951,16381])
private def e67 : Entry := (12242,63977179099848758991338275278244726098541095,2846412989865969617975451951920812642217434200615,0,[12241,5503,4831,751,127,13,1951,16381])
private def e68 : Entry := (12534272,454212260819856813203096079898854404332690407583626491000643732432531649395,10898566967544719944162063040567536908776172562687301369701526297781858089569514355,0,[12534271,1048573,131071,52813,751,151,43,1951,16381])
private def e69 : Entry := (1048574,105607547327308788410692997808314528734674566272256990132478546077325,869501462633504568726977663125963760379536437554868677221158398265192933005,0,[1048573,131071,52813,24481,751,151,43,1951,16381])
private def e70 : Entry := (5504,4454152731136092703567833814897552485,25957754583438431378738166925593022065765,0,[5503,3301,3061,751,151,1951,16381])
private def e71 : Entry := (4832,3100470752822353350923879840074785,6903337756535930526324358695347407905,0,[4831,3061,751,127,43,13,1951,16381])
private def e72 : Entry := (19633184,42497622478200139609544882903746263302996997032811122529765,828173945077820203428293071034677818111161420491395509358938691045,0,[19633183,4194271,3405823,6007,1531,43,1951,16381])
private def e73 : Entry := (4194272,4313104793623596421129513980268949097463384249251195,42182357546293955668232352901446383814135559195439451125115,0,[4194271,3405823,6007,4831,1531,127,43,1951,16381])
private def e74 : Entry := (33554168,61414636997217159229480530449270256185060872810470803882925,1303047480121993233192612864132849760122716580972597603931197129645,0,[33554167,3135487,6007,4831,1663,127,43,1951,16381])
private def e75 : Entry := (3405824,685542738276385319741957435190061090234749714344475,31534021935100663780742554666090345055489371596406350064155,0,[3405823,3135487,131071,6007,4831,127,43,1951,16381])
private def e76 : Entry := (4194272,2987670109521168121287800942557611566707914711766395,38834147786234515468454718727866192002999704357810390701435,0,[4194271,3135487,6007,4831,1663,127,43,1951,16381])
private def e77 : Entry := (3995648,4530894676828650676485459255675924142511918565,11798842391760745618470768646128684176859159190605285,0,[3995647,131071,6007,4831,1663,1531,127,43,16381])
private def e78 : Entry := (3135488,2919821435585838002691164803978893315060936165,9258855182756315809935676242156549255639348138880485,0,[3135487,131071,6007,4831,1663,127,43,1951,16381])
private def e79 : Entry := (195968,13954934964592305288387605902872627109275,4414978756215405983343073703592414711895809435,0,[195967,6007,4831,1663,127,43,1951,16381])
private def e80 : Entry := (131072,1872992514465695537800286518434978175515,2952924117611176767735179971135759534528240155,0,[131071,6007,4831,1663,1531,127,43,1951,16381])
private def e81 : Entry := (6008,186173915959791200545292766648755685,22529194998216056700072326991750726968805,0,[6007,4831,1663,1531,127,43,1951,16381])
private def e82 : Entry := (3062,937383562912395917638602916095,1428966623170343723105849450496255,0,[3061,751,151,127,43,13,1951,16381])
private def e83 : Entry := (1664,296269729524958516177365159645,776338286289539892690306316947165,0,[1663,1531,751,151,127,43,1951,16381])
private def e84 : Entry := (1048574,1061563356749317601680287581877268682601105,1271795206022826343670167418319910468936245670545,0,[1048573,131071,26407,191,151,43,47,1951,16381])
private def e85 : Entry := (770048,457417022915706231233473581749812430278875,933976063671541568840873653980211293703871041755,0,[770047,524287,131071,26407,191,151,43,1951,16381])
private def e86 : Entry := (5504,189831219201099070983465,1114237405234875514377489705,0,[5503,191,151,127,13,47,1951,16381])
private def e87 : Entry := (282,601607912483997890625,297886741331001766328385,0,[281,151,127,43,13,1951,16381])
private def e88 : Entry := (192,71277143112825209175,202478176491890880315735,0,[191,151,127,43,13,47,1951,16381])
private def e89 : Entry := (4,806690338901,5204736850005,1,[5,7,11,47,1951,16381])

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
  apply exclude e2 [e1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, by simp⟩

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
  apply exclude e9 [e7]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b7, by simp⟩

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
  apply exclude e12 [e5]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 [e10,e11]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, b11, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e4]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 [e6,e12,e13,e14]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b6, b12, b13, b14, by simp⟩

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
  apply exclude e20 [e16,e18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b16, b18, by simp⟩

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
  apply exclude e23 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 [e23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, by simp⟩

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
  apply exclude e27 [e26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b26, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b28 : excluded e28 := by
  apply exclude e28 [e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b24, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b29 : excluded e29 := by
  apply exclude e29 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 [e25,e27,e28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b25, b27, b28, by simp⟩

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
  apply exclude e33 [e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 [e21,e22]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b21, b22, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 [e19,e20]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b19, b20, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 [e29,e30,e32,e33,e34,e35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b29, b30, b32, b33, b34, b35, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 [e37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 [e3]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b3, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 [e15,e36,e38,e39,e40]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b15, b36, b38, b39, b40, by simp⟩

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
  apply exclude e44 [e43]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b43, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 [e42,e44]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b42, b44, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 [e45]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b45, by simp⟩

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
  apply exclude e50 [e48]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b48, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 [e49,e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b49, b50, by simp⟩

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
  apply exclude e54 [e47]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b47, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 [e52,e53,e54]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b52, b53, b54, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 [e46,e55]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b46, b55, by simp⟩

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
  apply exclude e59 [e58]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b58, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 [e57,e59]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b57, b59, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 [e56]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b56, by simp⟩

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
  apply exclude e64 [e62,e63]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b62, b63, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 [e64,e65]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b64, b65, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 [e41,e60,e61,e66]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b41, b60, b61, b66, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b68 : excluded e68 := by
  apply exclude e68 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b69 : excluded e69 := by
  apply exclude e69 [e68]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b68, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b70 : excluded e70 := by
  apply exclude e70 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 [e2,e67]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, b67, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 [e72]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b72, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 [e74]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b74, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 [e75,e76]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b75, b76, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 [e73,e77,e78]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b73, b77, b78, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b81 : excluded e81 := by
  apply exclude e81 [e79,e80]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b79, b80, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 [e69,e70,e71]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b69, b70, b71, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b83 : excluded e83 := by
  apply exclude e83 [e81]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b81, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b84 : excluded e84 := by
  apply exclude e84 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b85 : excluded e85 := by
  apply exclude e85 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b86 : excluded e86 := by
  apply exclude e86 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b87 : excluded e87 := by
  apply exclude e87 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b88 : excluded e88 := by
  apply exclude e88 [e84,e85,e86]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b84, b85, b86, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e89 := by
  apply exclude e89 [e82,e83,e87,e88]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b82, b83, b87, b88, by simp⟩

private def baseSet : Finset ℕ := {31,47,61,1951,8191,16381}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 7 (insert 11 baseSet)))
    (odd : Odd a)
    (balance : (2^a + 1)*4398046511104*(∏ p ∈ X, (p+1)) = 2^a*5204736850005*(∏ p ∈ X, p)) :
    State 1 [5,7,11,47,1951,16381] 4 806690338901 5204736850005 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [5,7,11,47,1951,16381] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*1734912283335 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*1734912283335*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*1734912283335*(∏ q ∈ X,q)) = 2^a*5204736850005*(∏ q ∈ X,q) by ring, ← balance]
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
    have value : Nat.factorization (2^a*1734912283335) c = if c = 3 then 1 else if c ∈ [5,7,11,47,1951,16381] then 1 else 0 := by
      rw [show (1734912283335:ℕ) = 5*7*11*47*3*1951*16381 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 5).factorization,(by norm_num : Nat.Prime 7).factorization,
        (by norm_num : Nat.Prime 11).factorization,
        (by norm_num : Nat.Prime 47).factorization,(by norm_num : Nat.Prime 3).factorization,
        (by norm_num : Nat.Prime 1951).factorization,(by norm_num : Nat.Prime 16381).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [5,7,11,47,1951,16381] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*4398046511104*(∏ p ∈ X, A p) = 2^a*5204736850005 := by
    have h : ((2:ℚ)^a + 1)*4398046511104*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*5204736850005*(∏ p ∈ X,(p:ℚ)) := by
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
      if c ∈ X ∨ c ∈ [5,7,11,47,1951,16381] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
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
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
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
    have eq : (2:ℚ)^a * (4398046511104 * ∏ p ∈ X, A p) < 2^a*5204736850005 := by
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h103 h487 h1951 h16381
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have f (p q : ℕ) (hp : p ∈ R) (pr : q.Prime) (high : q ≠ 2) (miss : ¬q ∣ 10395)
      (div : q ∣ p+1) : q ∈ R :=
    force_prime (fun x hx => (prime x hx).1) balance hp pr high miss div
  have h61 := f 1951 61 h1951 (by norm_num) (by decide) (by decide) (by decide)
  have h31 := f 61 31 h61 (by norm_num) (by decide) (by decide) (by decide)
  have h8191 := f 16381 8191 h16381 (by norm_num) (by decide) (by decide) (by decide)
  have incl : baseSet ⊆ R := by
    simp [baseSet,insert_subset_iff,h31,h47,h61,h1951,h8191,h16381]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*4398046511104*(∏ p ∈ X, (p+1)) =
      2^(e+13)*5204736850005*(∏ p ∈ X, p) := by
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
  have absent₃ : p ≠ 103 := fun e => h103 (e ▸ mem)
  have absent₄ : p ≠ 487 := fun e => h487 (e ▸ mem)
  have absent : p ≠ 37 := fun e => h37 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
