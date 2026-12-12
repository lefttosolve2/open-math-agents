import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2

/-!
# Excluding 37 as the seventh prime

For @alanaut24's reduction, reserve an exceptional prime q from (2^a+1)/3,
using the ternary calculation in @muhuuh's sibling reduction. This costs a
factor of 3 and changes the product by less than one part in 10^20.
The prescribed prefix consumes two more factors, and all earlier ordinary
primes except 11, 13, 31, 37. For each subsequent root r the odd part of r+1
is a squarefree product of the available primes, possibly times 3. We bound
its whole path by charging 2/(r+1), using @adammcarter's path bound.

The scan enumerates roots in the relevant interval and charges all larger
ones to a tail estimate. It rejects composite candidates only by proper
gcds. Each recursive call removes the least remaining prime, updates the
available divisors, and tracks the exact deficit to the target as a/b.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace Residual37

private def M : ℕ := 10^20
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  let d := Nat.gcd p m
  d == 1 || d == p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  p != 23 && p != 137 && p != 547 &&
  screen 3 p &&
  screen 7765037197817751853751653265673351062696247676210216030991745510492562687249324430606783532774371780556573059455181848701164810024673345763872333971676770604908133675555880670068876744276777781551083196011630631335168366828263789563957511477564280867731017725515910985937171762807096832211860142669296126236650529793100270856644956374766574723187093765346946108471927482953286475460788580330427446103527059753402268246626698701536459899113826026635798852631389508818032524928777755985957840419415417692692858544589984462813723650322389299076967316385617978747315844375845006507843788098852625453778958797551817772388212743650859597936042108297239116410235137536950940527410230624308160491788590408527696259686211447859772653200449044426794785879243005428691027738624055312821939374907415571906365543211478718522048214922937767990683989249939101407889285553366141430241044747037066235909197644762808294672707566588557603257484977732341391733372993862722305412706941481821953783552495811537732922003358137374179568735571206927148010930303138845486289231413456847358685502076205387708158614236598613266566726649958289016905055245749173353022294806920569667683525991556730376527122868039156306573776704478513710941358255524431919052012282348355592849003746785724166456345 p &&
  screen 4883030897494584779580794694346104727719446617203544654154527397228427740106007431491744537618330440179808057432833229812544750127056987742669156161576600063007237923421826144235300304358662903438768506545969752812923991477238165492920181274984392755158835497019202054833188076580290062148845504297592840411899827595442994155310881846898936370815873341793673162603146122172806326743057727105506006967687599204521829421576652693188432563324904052024199274151466837787196490953775822890247028401763219805813421276095776483097810677104589472922837829094224981178649168463655350298384485857084827715918305293822992761398290010039709141452780914901034900938449119044602541731465331943157939204559686321738481151040642854707707973835457846993926776163192521734304063131789336164769528675106502297182779255536744769757875271430496109480375197925989891577444901885464947179507645074813849977047763337604308081165162371607225260317205660860462352882310461227170412030057121204776064438122506363995758537446719191969700476269403336081718975745375122923318056730377737435423162227073059202373179975692653998219612131585421610456121508728728487461859866524822231407367814662382434282730021812396755084660149948822669364256162912988880773919178395504520493571752567401633423439345 p &&
  screen 48817241760808336693843674943495074126573478975919500839351127925559251516233681033132640026210825462577216396172094263473267633409260045466055797307363770668460299754186140110515649226380992335599430734794014534928618989711020936145126376150796736912078680571364375365324396913059960545372383383905809131130020716841903732815131800455805941818757900096975301793644784697607311143838948629379197504903913392250069953337059946215614061005487376473901507196116731366176646340294299767669951912086508125078486380310939264750878230956302992911949800010120162779761862953582750637197665587320426342802162247951267129627543532714898814940918129048996925756033229571311321724890071134531912003214488578536385809513424856069129506712204691204528767877399049287563153671807830475064743144695821911181547573747923860625404182933549085276135431285604089441172207580840635762909289256481588556962620079623463131005119469162012747662454214265138170182222786490339327846060840671982010742707779223354121780798945070947909106836690907868212840491673792335974547781870633929077757619535986522642559742000365085052173068757461032808649849924667012177123471119425681339925772250637989303585152414406178082690637884929545903214990402260632980079725218432375328418273088649674448459239 p &&
  screen 209120643348997068120801794057338379545989664524194804332782613995549051347218697105927425875407028605569094868757957484939144763227932147302359309962753659783299018108925297185714525152321966753203069274225339434106319168603151164799003285745138729716086677214486082127678356983654324022617522034608423036439044705314134667604522541388328909529344463148534039541774910654656727586141752940221713454316189682465050499724584390950649234722772115957289107263911860654176406886093679132485627636162727619000483837673601993272394641061227566778542476548860256763991433427426875059325224114333694023808241721067333572402573105096432266232103490199028174772276185298990401352029973532568174597128880037074534834504083985722099102412638105088762146615629635333186365141241808108627774011190932006231209204649501637591163975833523334678867118757904165731790757436912452409214596535968554630842312477893077540719064675212312969246242166727798406478193885052469912250900292812364885244731534191969646316452126079597409691817551019549894276175116883520828044191175989894394707528482735685226179069959122236397561607059419672493122825684343209493405103117573973869671762125942061861543332209111992359142938961286017445599812200254137852589299239853874035890671747650657330073849 p &&
  screen 585268854198212290823330591415762102918171325499475877711117841907728256239009175745030144103425636020533673492716790566577909390867309222754469098985140490898090340559197161825497761771986061035289842548306578489384549510072358721188368012407877342682723751651096592565990994167619830949527465175646492591032939320392973238685078102707894599080709997208834406176457403700483089787698528781860812367424718411345848338343304601225357656656753278886466005481766611911225826512687978054371546007906206256783879990442048721893839339659021886840605959091213313472437285281345124952039235458874943265388489011276313929921508442391495533028683304704954257226857283512779696023094783333815881793568724464133555273904511845994481375513020687735922916113799381252649648237700801832798503990650494784475450787026744433586037072808207289708638489595203910744116291104794804030726737020213467967914376045858427027207800224134425894595321903468617551620474304033554186611953600356278603898042017558518348883163938965243770142784808792977375493533627703288920031630981152846267141367887300383078470818501357737074358832421035416704344639137044731136911792633055372896167729224780942926337972074967405706533928987848471878854463399050187636462989648164434746890097611467602192882351 p &&
  screen 49939094168863079312666036422056802860604793551190519131906500200996479412029800932844858531534058324608020520066244306205435568352878015373482697891510827677409273733456501039487398764971374054978147048061471674897650221487698054067838369042943053242378460815152289588382221578927873154554268391046610636092850623337941223605840407598892641060815912843512601431348110882396365688810883018157314451462062193775921903468358469034860899875140734504134482868748148479715694179465065070125450427237849462307301594208653314268790259506362531567647505190251691875260765028180260276602744794258966894036817556424655368457767191066047888079287758736951201773577718059538545687144292241650748035256196408207560245921444057025887637466511795257063949143853335211546136470449551003385090328792545658559609997573307428670634667725979721167851552485833577150020595826277430744818378086280823664216639185564016243175841085526029296330993108219119157253074330108336824867492574965395303008199931848093147001710443612609 p

private def seeds (j u : ℕ) : List ℕ → List ℕ
  | [] => if j = 0 then [1] else if j = 1 then [1,3] else if j = 2 then [1,3,9] else [1,3,9,27]
  | h :: t =>
    let l := seeds j u t
    l ++ (l.filter (fun v => h*v ≤ u)).map (h * ·)

private def dyads (lo u : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    cond (Nat.ble n u)
      (cond (Nat.ble (lo+1) n && keep (n-1))
        (n :: dyads lo u k (2*n)) (dyads lo u k (2*n))) []

private def roots (j lo u : ℕ) (H : List ℕ) :=
  (seeds j u H).flatMap fun v => dyads lo u 60 ((2*v) <<< (if 2*v ≤ lo then Nat.log2 (lo / (2*v)) + 1 else 0))

private def costAux (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: l => cond (Nat.ble x n) (2*M/n+1 + costAux x l) (costAux x l)

private def cost (l : List ℕ) (x : ℕ) : ℕ := costAux x l

private def tail (u : ℕ) (H : List ℕ) : ℕ := 2 + (2*H.length + 8)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then 0 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

-- Entries record b, a, the minimum prime, the remaining ternary budget, and H.
-- Compare all five fields when reusing an already certified subtree.
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    let u := 64*b/a
    let l := roots j (max lo (b/a)) u H
    let g := a*M/b
    let t := tail u H
    decide (j ≤ 1 ∧ 0 < u ∧ u < 2^60 ∧ t < g) && l.all fun n =>
      decide (t + cost l n < g) ||
      cuts.contains (b*(n-1), a*n-b, n, left j n, nextH H n) ||
      scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))

private lemma cost_eq (l : List ℕ) (x : ℕ) :
    cost l x = ((l.filter (fun n => x ≤ n)).map fun n => 2*M/n+1).sum := by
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
        ⟨ih tg hw (Nat.dvd_of_mul_dvd_mul_left ph.pos dv'),decide_eq_true hv⟩,rfl⟩)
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

private lemma dyad_mem {lo u n v i k : ℕ} (h : n = 2^i * v) (le : n ≤ u)
    (lt : lo < n) (pass : keep (n-1) = true) (fuel : i < k) : n ∈ dyads lo u k v := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    have vu : v ≤ u := le_trans (Nat.le_mul_of_pos_left v (by positivity : 0 < 2^i)) (h ▸ le)
    rw [dyads, Nat.ble_eq.mpr vu, cond_true]
    cases i with
    | zero => simp only [pow_zero,one_mul] at h; subst v; simp [Nat.ble_eq.mpr (show lo+1 ≤ n from lt),pass]
    | succ j =>
      rw [pow_succ,mul_assoc] at h
      have mem := ih h (by omega)
      cases (Nat.ble (lo+1) v && keep (v-1)) <;> simp [mem]

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (out : p ∉ ({23,137,547} : Finset ℕ)) (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (bound : u < 2^60) :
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
  refine List.mem_flatMap.mpr ⟨v,hv,dyad_mem rep le lt ?_ ?_⟩
  · simp at out
    simp [keep,forceNat_eq,screen_ok _ hp,out.1,out.2.1,out.2.2]
  · have h : 2^i ∣ p+1 := e ▸ dvd_mul_right _ _
    by_contra! bad
    exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) (show 60 ≤ i by omega)).trans
      ((Nat.le_of_dvd (by omega) h).trans le))

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private lemma cover {T : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ n ∈ T, P n ∨ Q n) {a b : ℚ}
    (pa : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, P n) → ∑ n ∈ X, W n ≤ a)
    (qb : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, Q n) → ∑ n ∈ X, W n ≤ b) :
    ∑ n ∈ T, W n ≤ a+b := by
  rw [← sum_filter_add_sum_filter_not T P]
  exact add_le_add (pa _ (filter_subset _ _) fun _ hn => (mem_filter.mp hn).2)
    (qb _ (filter_subset _ _) fun n hn => (h n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * (2*v)) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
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

private lemma roots_tail {j u : ℕ} {H : List ℕ} (cap : j ≤ 1) (hu : 0 < u)
    (T : Finset ℕ) (ok : ∀ n ∈ T, u < n ∧ 2 ∣ n ∧ Supported j H n)
    (unique : ∀ n ∈ T, ∀ m ∈ T, ∀ h ∈ H, h ∣ n → h ∣ m → n = m) :
    ∑ n ∈ T, W n ≤ (2*(H.length : ℚ) + 8) / (u : ℚ) := by
  classical
  rw [add_div]
  apply cover (fun n => ∃ h ∈ H, h ∣ n) (fun n => ¬∃ h ∈ H, h ∣ n) (fun _ _ => em _)
  · intro X sub h
    choose! f mem dv using h
    have card : X.card ≤ H.length := by
      refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
      · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
      · intro x hx y hy e
        exact unique x (sub hx) y (sub hy) (f x) (mem _ hx) (dv _ hx) (e.symm ▸ dv y hy)
    calc ∑ n ∈ X, W n ≤ ∑ _n ∈ X, 2 / (u : ℚ) := by
            refine sum_le_sum (fun n hn => div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
            exact_mod_cast (ok n (sub hn)).1.le
         _ = 2*(X.card : ℚ) / u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr
  · intro X sub ns
    let D (v n : ℕ) := ∃ i : ℕ, n = 2^i * (2*v)
    have forms : ∀ n ∈ X, D 1 n ∨ D 3 n := by
      intro n hn
      obtain ⟨gt,even,supp⟩ := ok n (sub hn)
      have empty : Supported 1 [] n := by
        refine ⟨supp.1.trans cap,?_⟩
        intro c pc dv
        rcases supp.2 c pc dv with h | h | ⟨h,_⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact (ns n hn ⟨c,h,dv⟩).elim
      obtain ⟨v,hv,eq⟩ := odd_part (by decide : 1 ≤ 3) (fun _ h => by simp at h) (by omega) even empty (le_refl n)
      simp [seeds] at hv
      rcases hv with rfl | rfl
      · exact Or.inl eq
      · exact Or.inr eq
    have bound : ∀ v : ℕ, ∀ Y : Finset ℕ, Y ⊆ X → (∀ n ∈ Y, D v n) → ∑ n ∈ Y, W n ≤ 4 / (u : ℚ) :=
      fun _ Y s => dyad_sum hu Y (fun n hn => (ok n (sub (s hn))).1.le)
    rw [show 8/(u : ℚ) = 4/u + 4/u by ring]
    exact cover (D 1) (D 3) forms (bound 1) (bound 3)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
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

private lemma path_loss (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, W (q+1)) ≤ (∏ q ∈ Q, B q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp : (2 : ℚ) ≤ p := by exact_mod_cast high p (mem_insert_self p Q)
    have eq : (B p)⁻¹ = 1 - W (p+1) := by
      simp only [B,W,inv_div,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    have pos : 0 ≤ 1 - W (p+1) := by
      rw [← eq]; unfold B
      exact inv_nonneg.mpr (div_nonneg (by positivity) (by linarith))
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, W (q+1) := sum_nonneg (fun _ _ => by unfold W; positivity)
    have pn : 0 ≤ W (p+1) := by unfold W; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.loss (s : State j H lo a b P) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, W n := by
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
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, B q := by
    refine path_bound f B P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => one_add_le_B (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact B_step (high _ h) (s.step hp h ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, B q := by
      apply prod_pos
      intro q hq
      have h : (2 : ℚ) ≤ q := by exact_mod_cast high q (mem_filter.mp hq).1
      exact div_pos (by positivity) (by linarith)
    have loss : (∏ q ∈ Q, B q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma list_cost (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n) :
    (∑ n ∈ X, W n) * (M : ℚ) ≤ ((l.map fun n => 2*M/n+1).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X W h,add_mul]
      refine add_le_add ?_ key
      have eq : W n * (M : ℚ) = ((↑(2*M) : ℚ)) / n := by unfold W; push_cast; ring
      rw [eq]
      simpa only [Nat.cast_add,Nat.cast_one] using roundup (n := 2*M) (pos n h)
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P) (cap : j ≤ 1)
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail u H + (l.map fun n => 2*M/n+1).sum := by
  obtain ⟨T,prop,loss⟩ := s.loss
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  have ht : ∑ n ∈ T.filter (fun n => u < n), W n ≤
      (2*(H.length : ℚ) + 8) / (u : ℚ) := by
    apply roots_tail cap hu
    · intro n hn
      obtain ⟨mem,gt⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact ⟨gt,s.even hp,supp⟩
    · intro n hn m hm c hc d e
      obtain ⟨p,hp,rfl,_⟩ := prop n (mem_filter.mp hn).1
      obtain ⟨q,hq,rfl,_⟩ := prop m (mem_filter.mp hm).1
      exact congrArg (·+1) (s.unique p hp q hq c (Or.inr hc) d e)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), W n) * (M : ℚ) ≤
      ((l.map fun n => 2*M/n+1).sum : ℕ) := by
    apply list_cost
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      omega
  have tf : ((2*(H.length : ℚ) + 8) / u) * M + 1 ≤ (tail u H : ℚ) := by
    have h := roundup (n := (2*H.length+8)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  rw [← sum_filter_add_sum_filter_not T (fun n => u < n)] at loss
  have hl := mul_le_mul_of_nonneg_right loss (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.2.2.1 e.2.1 e.1 X →
    (∀ p ∈ X, p ∉ ({23,137,547} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({23,137,547} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 64*b/a
    let l := roots j (max lo (b/a)) u H
    change (decide (j ≤ 1 ∧ 0 < u ∧ u < 2^60 ∧ tail u H < a*M/b) && l.all (fun n =>
      decide (tail u H + cost l n < a*M/b) ||
      cuts.contains (b*(n-1), a*n-b, n, left j n, nextH H n) ||
      scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨cap,hu,ur,low⟩ := of_decide_eq_true check
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (out p hp) (s.even hp) sup (s.lower hp) le ur

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold cap hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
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
      apply s.threshold cap hu (l.filter (fun n => p+1 ≤ n))
      intro r hr sp le
      exact List.mem_filter.mpr ⟨inside r hr sp le,decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩
    · have key := closed _ (List.contains_iff_mem.mp prev)
      exact key _ (s.remove hp first) (fun r hr => out r (mem_of_mem_erase hr))
    · exact ih (s.remove hp first) (fun r hr => out r (mem_of_mem_erase hr)) recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 32 e.2.2.2.2 e.2.2.2.1 e.2.2.1 e.2.1 e.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 32 s out pass

private def entry0 : Entry := (90938564061345,1773029730465,74,0,[73,47,31,13,11])
private def entry1 : Entry := (195094263037866698972033236616785600643063037855,163228905541576724662309641457064509652895,1048574,1,[1048573,131071,18541,16381,103,43,31])
private def entry2 : Entry := (2707510351928272251260552407755,30668115261075948996455115,18542,1,[18541,16381,103,43,31])
private def entry3 : Entry := (3820245850644276488065762986855,103283072493596872745683815,26162,1,[26161,16381,73,43,31])
private def entry4 : Entry := (2951038134652829086229704855515,31368998184529320739459035,25112,1,[25111,13183,8191,127,31])
private def entry5 : Entry := (3880854299734792517803494223395,78279147862689539649318435,33024,0,[33023,13183,8191,127,73,31])
private def entry6 : Entry := (3294195768884291828923772721315,48681641897904932369488035,28032,0,[28031,13183,8191,127,43,31])
private def entry7 : Entry := (193496384732181373436530441769510149550737354705946505,3829876518161612123971635458206665900692424585,524288,1,[524287,507901,262111,131071,9343,127,103,43])
private def entry8 : Entry := (380924680974126654094711607387635368826563647415,757444576946604953811881524777233487157175,524222,1,[524221,253951,131071,9343,127,103,43])
private def entry9 : Entry := (380972639810083802623996490988421266252158107005,757631425606210282196108947093391898738045,524288,1,[524287,262111,253951,131071,9343,127,103,43])
private def entry10 : Entry := (1408051431684199440621077706886273393359465,8085449849617497008102005960098839145,507902,1,[507901,131071,9343,8191,127,103,43])
private def entry11 : Entry := (306601064279860469712883823260262053736886233565,325991285835265416526001625288080088558045,524288,1,[524287,253951,210943,131071,9343,8191,127,43])
private def entry12 : Entry := (584796236183350854995229374865793074664995,1737189334904892485659086227710481955,253952,1,[253951,210943,131071,9343,8191,127,43])
private def entry13 : Entry := (2146028482528361678127758812159069845,14082326349452996301732779839125,196584,0,[196583,131071,9343,127,103,43,31])
private def entry14 : Entry := (2302791625878027080008463738539297245,15908443173445846323980712757725,210944,1,[210943,131071,9343,8191,127,43,31])
private def entry15 : Entry := (2861374948922294439578930985964330365,22415319611472736988213458689405,262112,1,[262111,131071,9343,127,103,43,31])
private def entry16 : Entry := (2772295056879587637396023451196735965,21377637627922482379470900707805,253952,1,[253951,131071,9343,8191,127,103,43])
private def entry17 : Entry := (17569039878218881980060148610595,255412926114385439331366435,210944,1,[210943,9343,8191,127,43,31])
private def entry18 : Entry := (10916653436606225757709256711715,127166909748805711855705635,131072,1,[131071,9343,8191,127,103,43,31])
private def entry19 : Entry := (223851789020164536617591205,19358372815890007384485,25112,1,[25111,8191,127,103,31])
private def entry20 : Entry := (88137574690070756781415485,2218117874857702022205,9888,0,[9887,8191,127,73,43,31])
private def entry21 : Entry := (146028280671391632126668055,9529521946525055610135,16382,1,[16381,127,103,73,43,31])
private def entry22 : Entry := (95055219876628348291719765,3091793507690142179925,10664,1,[10663,8191,127,103,73])
private def entry23 : Entry := (83288091466504610155635165,1605644235346300674525,9344,1,[9343,8191,127,103,43,31])
private def entry24 : Entry := (5989066680809215118115,399336862601071395,5504,1,[5503,127,103,73,31])
private def entry25 : Entry := (6685596332947666449315,572321100283327395,6144,0,[6143,127,103,73,43,31])
private def entry26 : Entry := (8914491219790710709155,1125870660866546595,8192,1,[8191,127,103,73,43,31])
private def entry27 : Entry := (2742594896537360865,7748185609509345,384,0,[383,103,61,43,37])
private def entry28 : Entry := (90614470371446623897390095,17910792222246598609935,5504,1,[5503,1951,1663,73])
private def entry29 : Entry := (5075145819849105,7571285377425,74,1,[73,61,43,13])
private def entry30 : Entry := (267380203643925769184111419095,40806098184520792052784855,7934,0,[7933,1663,751,127,43,37])
private def entry31 : Entry := (51037245453774113414395515,18587605952041618847355,6008,0,[6007,1663,127,43,37,31])
private def entry32 : Entry := (5706771962262275960055,1352398096920685815,1118,0,[1117,751,127,37,31])
private def entry33 : Entry := (8496295231192627503645,4507972900005700125,1664,0,[1663,751,127,43,37,31])
private def entry34 : Entry := (5517354797639685,3550944962565,104,0,[103,47,43,37,31])
private def entry35 : Entry := (83199111800805,1464038664165,74,1,[73,43,31,13])
private def entry36 : Entry := (69522545477385,1041808525065,62,1,[61,43,37,13])
private def entry37 : Entry := (1616803383195,60422997915,62,1,[61,37,13,11])
private def entry38 : Entry := (1139713860285,35185844925,44,1,[43,37,31,13])
private def entry39 : Entry := (26504973495,1402064055,38,1,[37,31,13,11])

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
  apply exclude entry2 [entry1]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block1,by simp⟩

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
  apply exclude entry5 []
  · decide +kernel
  · simp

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
  apply exclude entry11 []
  · decide +kernel
  · simp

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
  apply exclude entry14 [entry12]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block12,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block15 : excluded entry15 := by
  apply exclude entry15 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block16 : excluded entry16 := by
  apply exclude entry16 [entry7,entry8,entry9,entry10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block7,block8,block9,block10,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block17 : excluded entry17 := by
  apply exclude entry17 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block18 : excluded entry18 := by
  apply exclude entry18 [entry13,entry14,entry15,entry16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block13,block14,block15,block16,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block19 : excluded entry19 := by
  apply exclude entry19 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block20 : excluded entry20 := by
  apply exclude entry20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block21 : excluded entry21 := by
  apply exclude entry21 [entry2,entry3]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block2,block3,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block22 : excluded entry22 := by
  apply exclude entry22 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block23 : excluded entry23 := by
  apply exclude entry23 [entry17,entry18]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block17,block18,by simp⟩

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
  apply exclude entry26 [entry4,entry5,entry6,entry19,entry20,entry21,entry22,entry23]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block4,block5,block6,block19,block20,block21,block22,block23,by simp⟩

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
  apply exclude entry29 [entry28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block28,by simp⟩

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
  apply exclude entry33 [entry30,entry31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block30,block31,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block34 : excluded entry34 := by
  apply exclude entry34 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block35 : excluded entry35 := by
  apply exclude entry35 [entry24,entry25,entry26]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block24,block25,block26,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block36 : excluded entry36 := by
  apply exclude entry36 [entry27,entry29]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block27,block29,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block37 : excluded entry37 := by
  apply exclude entry37 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block38 : excluded entry38 := by
  apply exclude entry38 [entry32,entry33,entry34,entry35,entry36]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block32,block33,block34,block35,block36,by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block39 : excluded entry39 := by
  apply exclude entry39 [entry0,entry37,entry38]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨block0,block37,block38,by simp⟩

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
  · decide
  · exact small
  · exact near

private lemma peel {X : Finset ℕ} (s0 : State 3 [] 4 115 243 X)
    (sub : insert 37 ({5,7,11,13,19,31} : Finset ℕ) ⊆ X)
    (low : ∀ p ∈ X, p < 38 → p ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ))
    (out : ∀ p ∈ X, p ∉ ({23,137,547} : Finset ℕ))
    (pass : excluded entry39) : False := by
  have h5 := sub (show 5 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s1 := s0.remove (p := 5) h5 (by
    intro r hr
    by_contra! le
    have := low r hr (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  have h7 := sub (show 7 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s2 := s1.remove (p := 7) (by simp [h7]) (by
    intro r hr
    simp only [mem_erase] at hr
    by_contra! le
    have := low r hr.2 (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  have h11 := sub (show 11 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s3 := s2.remove (p := 11) (by simp [h11]) (by
    intro r hr
    simp only [mem_erase] at hr
    by_contra! le
    have := low r hr.2.2 (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  have h13 := sub (show 13 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s4 := s3.remove (p := 13) (by simp [h13]) (by
    intro r hr
    simp only [mem_erase] at hr
    by_contra! le
    have := low r hr.2.2.2 (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  have h19 := sub (show 19 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s5 := s4.remove (p := 19) (by simp [h19]) (by
    intro r hr
    simp only [mem_erase] at hr
    by_contra! le
    have := low r hr.2.2.2.2 (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  have h31 := sub (show 31 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s6 := s5.remove (p := 31) (by simp [h31]) (by
    intro r hr
    simp only [mem_erase] at hr
    by_contra! le
    have := low r hr.2.2.2.2.2 (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  have h37 := sub (show 37 ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ) by decide)
  have s7 := s6.remove (p := 37) (by simp [h37]) (by
    intro r hr
    simp only [mem_erase] at hr
    by_contra! le
    have := low r hr.2.2.2.2.2.2 (by omega)
    simp only [mem_insert,mem_singleton] at this
    omega)
  apply pass _ s7
  intro r hr
  simp only [mem_erase] at hr
  exact out r hr.2.2.2.2.2.2.2

end Residual37

open Residual37

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro a P _ ha hP E floor hmod pref low
  obtain ⟨q,mem,dv,three,ordinary⟩ := reserve hP E hmod
  have large := floor q mem dv
  obtain ⟨small,near⟩ := norms ha hP E mem large
  have st := startState (fun p hp => ⟨(hP p (mem_of_mem_erase hp)).1,
    (hP p (mem_of_mem_erase hp)).2.1⟩) three ordinary small near
  refine peel st ?_ (fun p hp => low p (mem_of_mem_erase hp))
    (fun p hp => (hP p (mem_of_mem_erase hp)).2.2) block39
  intro p hp
  apply mem_erase.mpr
  refine ⟨?_,pref hp⟩
  simp only [mem_insert,mem_singleton] at hp
  omega
