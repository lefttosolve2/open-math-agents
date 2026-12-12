import OMAStatements.S_mo_450436

-- Reduction mo-450436.R1
-- Credit: @inflation
-- uses note #1458057
-- uses note #1458209
-- uses note #1457219
-- uses note #1460007

/-!
# A certified lower bound and the remaining upper bounds for the quintic census

The unconditional theorem census_lower constructs 27 different isomorphism
classes. The graph6 data are from note #1458057. In that order the records,
with a final newline, have SHA-256
f2e5186fefe74181da10f09f0df7a4f1162b7278cc09d7e0129ae7e1aa86bb74.
The common-vertex obstruction and the length-four walk idea follow #1458209.
Here we separate the graphs by the sum of the cubes of their return counts.

The upper bound is split using the computational census in notes #1457219
and #1460007. If two vertices leave three nonempty mutually separated
parts, split_sizes proves that their orders are 5,6,7 or 6,6,6. The first
two hypotheses ask for at most 7 and 18 models of these shapes, respectively.
The next covers the remaining separating pairs by two exceptional models.
The last concerns graphs surviving every two-vertex deletion. No external
enumeration or Hamiltonian search is assumed in the lower bound.
-/

namespace OMA.R_mo_450436_R1
open SimpleGraph OMA.S_mo_450436 Finset

/-- Deleting one position leaves a connected linear order on the remaining
positions of the cycle. -/
lemma cycle_const (g : Fin 20) (P : Fin 20 → Prop)
    (step : ∀ i j, i ≠ g → j ≠ g → (cycleGraph 20).Adj i j → P i → P j) :
    ∀ i j, i ≠ g → j ≠ g → P i → P j := by
  have dec : ∀ a i : Fin 20, i ≠ a → i ≠ a+1 →
      i-1 ≠ a ∧ ((i-1)-a).val < (i-a).val ∧ (cycleGraph 20).Adj i (i-1) := by
    decide +kernel
  have hc (i : Fin 20) (hi : i ≠ g) : P i ↔ P (g+1) := by
    induction e : (i-g).val using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases hi' : i = g+1
      · rw [hi']
      obtain ⟨h₁,h₂,h₃⟩ := dec g i hi hi'
      rw [e] at h₂
      exact (Iff.intro (step i _ hi h₁ h₃) (step _ i h₁ hi h₃.symm)).trans
        (ih _ h₂ _ h₁ rfl)
  exact fun i j hi hj => (hc j hj).mpr ∘ (hc i hi).mp

/-- Each region attached only through x and a gate has to use a cycle edge
at x. Otherwise deletion of the gate would separate it from x. -/
lemma must_enter (G : SimpleGraph (Fin 20)) (e : Equiv.Perm (Fin 20))
    (he : ∀ i j, (cycleGraph 20).Adj i j → G.Adj (e i) (e j))
    (x g : Fin 20) (A : Fin 20 → Prop) (hx : ¬ A x) (hg : ¬ A g)
    (hne : x ≠ g) (ha : ∃ u, A u)
    (hc : ∀ u v, A u → G.Adj u v → A v ∨ v = x ∨ v = g) :
    A (e (e.symm x - 1)) ∨ A (e (e.symm x + 1)) := by
  by_contra h
  have step : ∀ i j, i ≠ e.symm g → j ≠ e.symm g →
      (cycleGraph 20).Adj i j → A (e i) → A (e j) := by
    intro i j _ hj hij hi
    rcases hc _ _ hi (he _ _ hij) with hv | hv | hv
    · exact hv
    · have hjx : j = e.symm x := by rw [← hv, e.symm_apply_apply]
      have hp : i ∈ (cycleGraph 20).neighborSet j := hij.symm
      rw [hjx, cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact (h (.inl hi)).elim
      · exact (h (.inr hi)).elim
    · exact (hj (by rw [← hv, e.symm_apply_apply])).elim
  obtain ⟨u, hu⟩ := ha
  have hu' : u ≠ g := by rintro rfl; exact hg hu
  have hf := cycle_const (e.symm g) (fun i => A (e i)) step (e.symm u) (e.symm x)
    (e.symm.injective.ne hu') (e.symm.injective.ne hne) (by simpa using hu)
  exact hx (by simpa using hf)

/-- Three disjoint regions must take three different neighbors of the same
vertex x in a spanning cycle. The gates need not be different. -/
lemma three_gates_nonhamiltonian (G : SimpleGraph (Fin 20)) (x : Fin 20)
    (g : Fin 3 → Fin 20) (A : Fin 3 → Fin 20 → Prop)
    (disj : ∀ i j u, A i u → A j u → i = j)
    (gate : ∀ i, x ≠ g i ∧ ¬ A i x ∧ ¬ A i (g i) ∧ (∃ u, A i u) ∧
      ∀ u v, A i u → G.Adj u v → A i v ∨ v = x ∨ v = g i) :
    ¬ G.IsHamiltonian := by
  intro ham
  obtain ⟨p,hp⟩ := ham.exists_isHamiltonianCycle x
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := G) (n := 20) (by decide)).mpr
    ⟨x,p,hp.isCycle,by simpa using hp.length_eq⟩
  let e := Equiv.ofBijective f.toHom f.injective.bijective_of_finite
  have hit (i : Fin 3) : A i (e (e.symm x-1)) ∨ A i (e (e.symm x+1)) := by
    obtain ⟨hne,hx,hg,ha,hc⟩ := gate i
    exact must_enter G e (fun _ _ => f.toHom.map_rel') x (g i) (A i) hx hg hne ha hc
  have h01 := fun u => fun h₀ h₁ => (by decide : (0 : Fin 3) ≠ 1) (disj 0 1 u h₀ h₁)
  have h02 := fun u => fun h₀ h₂ => (by decide : (0 : Fin 3) ≠ 2) (disj 0 2 u h₀ h₂)
  have h12 := fun u => fun h₁ h₂ => (by decide : (1 : Fin 3) ≠ 2) (disj 1 2 u h₁ h₂)
  rcases hit 0 with h₀ | h₀ <;> rcases hit 1 with h₁ | h₁ <;>
    rcases hit 2 with h₂ | h₂ <;> first | exact h01 _ h₀ h₁ | exact h02 _ h₀ h₂ | exact h12 _ h₁ h₂

lemma connected_by_rank {V : Type} (G : SimpleGraph V) (r : V) (rank : V → ℕ)
    (h : ∀ u, u ≠ r → ∃ v, G.Adj u v ∧ rank v < rank u) : G.Connected := by
  refine (connected_iff_exists_forall_reachable G).mpr ⟨r, fun u => ?_⟩
  induction e : rank u using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases hu : u = r
    · subst u; exact Reachable.rfl
    obtain ⟨v,hv,hlt⟩ := h u hu
    rw [e] at hlt
    exact (ih _ hlt v rfl).trans hv.symm.reachable

lemma deletion_certificate (G : SimpleGraph (Fin 20))
    (d : Fin 20 → Fin 20 → ℕ)
    (h : ∀ z u, u ≠ z → u ≠ (if z = 0 then 1 else 0) →
      ∃ v, v ≠ z ∧ G.Adj u v ∧ d z v < d z u) : TwoConnected G := by
  have del (z : Fin 20) : (G.induce {w | w ≠ z}).Connected := by
    let r : {w : Fin 20 | w ≠ z} := ⟨if z=0 then 1 else 0, by
      change (if z=0 then (1:Fin 20) else 0) ≠ z
      split <;> omega⟩
    refine connected_by_rank _ r (fun u => d z u.val) ?_
    rintro ⟨u,hu⟩ hne
    obtain ⟨v,hv,hadj,hlt⟩ := h z u hu (fun e => hne (Subtype.ext e))
    exact ⟨⟨v,hv⟩,hadj,hlt⟩
  refine ⟨⟨fun u v => ?_⟩,del⟩
  have : ∃ z : Fin 20, u ≠ z ∧ v ≠ z := by
    have h3 : ∀ i j : Fin 20, ∃ k, i ≠ k ∧ j ≠ k := by decide +kernel
    exact h3 u v
  obtain ⟨z,hu,hv⟩ := this
  exact ((del z) ⟨u,hu⟩ ⟨v,hv⟩).map (Embedding.induce {w | w ≠ z}).toHom

/-- The inner sum counts closed walks of length four based at u. Cubing
before summation separates the examples without sorting the vertex counts. -/
lemma walk_mass_invariant (M N : Fin 20 → Fin 20 → Bool) (e : Equiv.Perm (Fin 20))
    (h : ∀ u v, M u v = N (e u) (e v)) :
    (∑ u : Fin 20, (∑ v : Fin 20, (∑ w : Fin 20,
        if M u w && M v w then 1 else 0 : ℕ)^2)^3) =
    (∑ u : Fin 20, (∑ v : Fin 20, (∑ w : Fin 20,
        if N u w && N v w then 1 else 0 : ℕ)^2)^3) := by
  refine Fintype.sum_equiv e _ _ fun u => ?_
  refine congrArg (fun n : ℕ => n^3) ?_
  refine Fintype.sum_equiv e _ _ fun v => ?_
  refine congrArg (fun n : ℕ => n^2) ?_
  refine Fintype.sum_equiv e _ _ fun w => ?_
  rw [h, h]

lemma certificate_count (M : Fin 27 → Fin 20 → Fin 20 → Bool)
    (D : Fin 27 → Fin 20 → Fin 20 → ℕ)
    (X : Fin 27 → Fin 20) (B : Fin 27 → Fin 3 → Fin 20)
    (A : Fin 27 → Fin 3 → Fin 20 → Bool) (S : Fin 27 → ℕ)
    (valid : ∀ i, (∀ u v, M i u v = M i v u) ∧ (∀ u, ¬ M i u u = true) ∧
      (∀ u, (∑ v : Fin 20, if M i u v then 1 else 0 : ℕ) = 5) ∧
      (∀ z u, u ≠ z → u ≠ (if z=0 then 1 else 0) →
        ∃ v, v ≠ z ∧ M i u v = true ∧ D i z v < D i z u) ∧
      (∀ j k u, A i j u = true → A i k u = true → j=k) ∧
      (∀ j, X i ≠ B i j ∧ ¬ A i j (X i) = true ∧ ¬ A i j (B i j) = true ∧
        (∃ u, A i j u = true) ∧ ∀ u v, A i j u = true → M i u v = true →
          A i j v = true ∨ v = X i ∨ v = B i j) ∧
      (∑ u : Fin 20, (∑ v : Fin 20, (∑ w : Fin 20,
        if M i u w && M i v w then 1 else 0 : ℕ)^2)^3) = S i)
    (distinct : ∀ i j, S i = S j → i = j) :
    27 ≤ Nat.card (Quotient upToIso) := by
  classical
  let G : Fin 27 → SimpleGraph (Fin 20) :=
    fun i => SimpleGraph.mk' ⟨M i,(valid i).1,(valid i).2.1⟩
  have adj (i u v) : (G i).Adj u v ↔ M i u v = true := Iff.rfl
  have eligible (i : Fin 27) : Eligible (G i) := by
    obtain ⟨_,_,regular,rank,sep,gates,_⟩ := valid i
    refine ⟨deletion_certificate _ (D i) rank, ?_,
      three_gates_nonhamiltonian _ (X i) (B i) (fun j u => A i j u = true) sep gates⟩
    intro u
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
    simpa only [adj] using regular u
  let F : Fin 27 → Quotient upToIso := fun i => Quotient.mk upToIso ⟨G i, eligible i⟩
  have inj : Function.Injective F := by
    intro i j h
    obtain ⟨e⟩ : Nonempty (G i ≃g G j) := Quotient.exact h
    apply distinct
    have hi := (valid i).2.2.2.2.2.2
    have hj := (valid j).2.2.2.2.2.2
    rw [← hi, ← hj]
    apply walk_mass_invariant _ _ e.toEquiv
    intro u v
    apply Bool.eq_iff_iff.mpr
    exact e.map_adj_iff.symm
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective F inj

/- All data are checked below. The graphs come from note #1458057.
Bit 20*u+v records adjacency. For each removed vertex z, the three bits
starting at 3*(20*z+u) store the rank at u. Bit 20*j+u records membership
of u in region j. Each rank strictly decreases on an available edge toward
the chosen root. The last column is a checksum proved invariant above. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 120000000 in
lemma census_lower : 27 ≤ Nat.card (Quotient upToIso) := by
  let edges : Fin 27 → ℕ := ![
    978481419185852144090593514148957206733638044448649613415464962998250844152576449169442931301622933493996425590407692350,
    484310221038669540186996350538164561486487461462190169699411367830048781268872637432425548704202658513856718424677285950,
    968468220897483093030975638146483747838359610821270107504191371202476817926150878346585473898201675345130391727938469950,
    323077057919096655723470090453964404343646290699710394021245521390406430115047786530569503127371378380000330907976204350,
    969093882238119901574778215781490435913387621583992182842472698172271529680304947850225031235724086354248263538953945150,
    152682919655075730471883621411849850114441636863028263725521078670396454774498224895387573063699664282514841154879550,
    645711766252178013804167015552438251672421763201818920196299201270800367424510135071491283343689038213974013408248332350,
    645711458836938848606493823466666399299341822331159309335101730687832447353139261896434285125597552752266488312247615550,
    645637580000199355320453478919531134555590677331680855071354487082313219103330935574819699805673704969893978109497049150,
    645711458493907145279661492918188810713207773392083731503609456243457924003714591387493673122693298378619387481752076350,
    60954961717169044628574643807936562757034989173103350733991576673448967228743741615954081054071154885320525048880037950,
    305446417806161889733513040624494557237259471689227322742485600751884759568782522298083277245778993218600212903231550,
    305885013406248832175940696876496943554401447229909234614117976807550535778618818154538900994792761088343600647897150,
    541856651273723054486205783875299527770660328285928128423754073462162747027385214920690715538176930167701980381708350,
    541921884491409283686226944067991729677330367616139599169724107122934235331196756680038843205507392682057885090316350,
    231522864971994191739058985822333321667388527811172396960643733740030632909273750258234005504131169592698810676543550,
    161617183430083753755524447737988114743000187877319169782857112471969584627141237818636845745659444310879216859624767550,
    161617183430235124926649879431715859968206970667744733743978672277004476240734501024103470867157717265559030393117605950,
    887664748988194163555108498976099139957153044414665719915016193883183859256551563043072618891340743551874686469970853950,
    504370430638300024456619614775173060258075759588095100437698772281425351333582922548527916878157967350852966017204748350,
    504370430638410112600163107662316243485369003227314843150039363936740088864742700270863147238408797656480921901820018750,
    75657318262101091170258730984711896665095583881821857622024218944856707548493620327458351033519512070490443234371698750,
    75657318262229527337726256164948037547517547892648135425571585020820922811393742016399618025360486467974622428961701950,
    146265646028792196790138655947307609387455056158056525591889763038098860377376784226455910315547735773641373339314290750,
    1149919355711113079080818346831476865313392607164743768664778816363215121015965210661668378130562738371850378325538111550,
    645859216162939898507291548944574477673371463920152144034803753598089298603855535395126952685988816941293126118972325950,
    305401626590233840262082186010102597551913038943295109463046783872991361230831020819247217323297864106461618831884350]
  let ranks : Fin 27 → ℕ := ![
    614945694874275390771320193142323442966026662364541832564714123950855781646520301360259835919428154456327092758134737176422964747908921758681069393832473210378770636907997916910990662064818044973973250010231914529547263374574170574838361782205768194685690647980542201575628791601810900423406329636634566998683649072167054702435746395894282481173324613831767168,
    614945694870360361811777980692717623445374031222618421482077327479356172363858899842242972992407588691706633401171008764332534377316562931156223495746304865316530833860814914871768570311242880681640110004482698148034897564567416839743717886949893617368726818008172451586908924188490038905365831305485199932968196889215552540848804717555349301051970079874013056,
    614945694905595622447657892739169999131247711499929121225808495722852655907811513504394739335592680573290767613844564473146407712647792378879836578521819970876689061285461933224767396093419359312638370056225645581646189854628194777167979384823937321879926711988993211565775511759767069384054778893428180280325009931193419880360780957441208783464145778532493568,
    614945695156157475858359489513942448453016104583027430514563469898827649998141210657473966664908889509000166459523182846933951430558757340469974056036594054860036456305174063734981268322229874021959330424175441624187875356790513612190039439613514205899071535343352338722542129975210791866170472793781563268807902585708679295971158158176319233999742042142333824,
    614945695156157475858359489513942448453016104583027430514563469898827649998141210657473966664908889509000166459523182846933951430558757340469974056036594054860036456305174063734981268322229874021959330424175441624187875356790513612190039439613514205899071535343352338722542129975210791866170472793781563268807902585689166143922443862925359860326849124756020096,
    614955078196443999811755511192624650035800280448513675810836411810406344664640199168378994898301113954568139432420548482920114047336611157865200259721130181069838529296505288078806070574246608497252032024680327408973371124601979614233757851760165698487316601725121475291245696595149736732382581031029542254234692656664207563843809337857033055117130399392277632,
    614946867785631437941832395449005274329095733486060242320001031845023686365712625191817561347065783717754642685145963633956613077328737341328405000365777791104676810201942645963455313517932140744649192586784562595139039780430300185357832510150086036937350459572434157122871872312508275208713541617237201681485044136878080677681062333630417081098996537220848384,
    614955078196443999811755511223186366939411462057254082948919914328984956220604451537720687467176908541538581028632680670137125380008412249511356872539967313542117121731605271850107485198489576370916410271191771733343902768827363225417759998913962178974609003970170868863702627451895196130103028747493031263389362108660437683500284440464458878769189758750911296,
    615020761486859523730682649618351445791077004299174306844608930642826646274067154403525807707063913132590743799528156299405416567975738666053372047922259246852882287448602492194815514967755971852932323056599835042253393756851652191230316035800191173399791023150151420325806496630382618476606354495373108762457581425293689201380222315740271366854870231440794752,
    614955078196443999811755511192624650035800280448513675810836411810406344664640199168378994898301113954568139432420548482920114047336611157865200259721130181069838529296505288078806070574246608497252032024680327408973371124601979614233757851760165698487316601725121475291245696595149736732382581031029542254240585431265925764404895427882424887454096831040525504,
    614945695156157475858359489513942448453016104583027430514563469898827649998141210657473966664908889509000166459523182846933951430558757340469974056036594054860036456305174063734981268322229874021959330424175441624187875356790513612190039439613514205899071544302331307433758973176314360252812120740094505619164213039159444064699149148141945750316948615030598464,
    615020761733506348181842033916352105011317969365680907936232097346680066954974773844579970524095553589690735605864257792174479458344617924061951979882577664975127454150770519870774004830695891853956087603722600087811019542186921448525933135879362704920643812784688719892579787073373419013575802108821069186019642557646176757964049724121355062296324838353684736,
    615020761518179755407020349184636285052686871822875847935461381510466539758602076997204367026199519200072556280417450876164184390912479485967822420637436260981414513123231327546787366573007468429342294354483239236169899484652254783160099077386272636903160093509128363611813737283218521069524675173408192455237927564016166595894919913173993915734852737155652416,
    615546227778863483406217826535716650537819634462063784364335040037503234318288186647957527470846635803977662120600511026022179689330726519829939906060774817694699465124277069134640537881546258401756641410618184546059375106127838494938231778144734214043035684808049841680466572408137057729036835070964762783140002085571641186622554723862384938653332633029485696,
    615546227810183715082099756749110359700790160599287626982611888810030554052651490896634354100557643349602523536643069468837406617033423739428871702951391027575173231258713007259820833700051707587435229409508488016289564432391476504320761677808491103290861226628578243057507633744636717792918535216438548688937486659767020440669638899833800710836096136096031872,
    619749960397357044219523449539155497701589850659745454989104161358574197492894975019298314465090616405706817094626855079993823053470773176187060640958672547738673228155547952065753095166282632524362851055955601067477379799182597198780064600030018850001549980024297219615834895781606644941293953041497312908046821327751661739764605780177554834691557256111629440,
    615546227778863483405762073071522563994815996531636498332300203411508062576069662835296819691527092733783046069019293777119561102770894705778400469945697428846148358462061176673565340841795210847354290580369031131775719770505131953463475407546761391332055974939726599299511317435606850063123008649832105001167703326094328498308816472304146447822685710018454656,
    615546227778863483405762073071522563994822173358214480223724813608493752605008262029719930466167896431309269555580570488917944127542105829998619730996938482163013119167340544056496269288563865043294929452806311723454341236370383663792653600821883295610343341046864959844276004618913862542038650715193176586974440721364390875894463373333692852191011830686852224,
    662847577381388463253592630011358923533504845250199220093487943876301409166794369247039859656378951827209549364545093693052100662773527660529434976402284400539507198463939804166063470201860660786003822432641578209988127692134895762957231746749993275812749888792994721114210472509146143029056777175194061171024408763077369126644352297887753965670488628972524672,
    691229941259063277261499679134791858557008103230120622760551977898347258978003029309027937349071648719291728011789033926481719388759481008854187349599348639346218296623000428554976668370723556838947666666182554503753664448988143020217477406648495019783608745652726571871682983754094740538606723785037097438719151380020718047553794525143341045992354631885034624,
    691229941259063277261499679134791858557008103230120622760551977898347258978003029309027937349071648719291728011789033926481719388759481008854187349599348639346218296623000428554976668370723556838947666666182554503753664448988143020217477406648495019783608745652726571871682983754094740538606723785037097438719151380020718047553794525143341045992354631885034624,
    653454851375859065759603537100579809724965383138201411961744427289269582555909691191798595455161401255490470325860214011310021713936520103498291636637136116469908242525286289577762175271653825461536622874959068377403243075763910155278433913745593457059668157032989984273309603831722488942421564758065575864128440946315080296761153404237152735641206064247771776,
    653454851375859065759603537100579809724965383138201411961744427289269582555909691191798595455161401255490470325860214011310021713936520103498291636637136116469908242525286289577762175271653825461536622874959068377403243075763910155278433913745593457059668157032989984273309603831722488942421564758065575864128440946315080296761153404237152735641206064247771776,
    653979291366511455200032796860741675758917357812584004261891869449430594122922997894524616279525877090908464142202224375002221581600006679474918501005949245804330990063878268706356016415494866984630854765157923631945760966097171153650439223048072723571890044992172548865240442508270704175369488633419493075578141373920033652695840466218189587427713241259479680,
    691229941259063277261499679134791858557008103230120622760551977898347258978003029309027937349071648719291728011789033926481719388759481008854187349599348639346218296623000428554976668370723556838947666666182554503753664448988143020217477406648495019783608745652726571871682983754094740538606723785037097438914081353152183220644403197318034409347056591501562496,
    614945841484279867708092005981052852365757665112440055147468388668224198750684348055742726985574907963289092335836313138859482690562294909110260924664618006323184301149028505958007002267352164899354060413069533748366689279037426957068031188109748738165972846865237264931191123072229735884321605682397644948564450826083829317541751882864006058698554659488548928,
    619749960397357044219523449539155497701589850659745454989104161358574197492894975019298314465090616405706817094626855079993823053470773176187060640958672547738673228155547952065753095166282632524362851055955601067477379799182597198780064600030018850001549980024297219615834895781606644941293953041497312908046821327751661739764605780177554834835672444187517504]
  let X : Fin 27 → Fin 20 := ![
    0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1,
    1, 1, 1, 1, 18, 18, 18, 18, 18, 18, 18, 6, 1]
  let B : Fin 27 → Fin 3 → Fin 20 := ![
    ![6,13,13], ![3,3,3], ![6,7,16], ![6,6,6], ![6,7,8],
    ![2,2,2], ![6,17,17], ![6,7,18], ![6,7,7], ![2,2,2],
    ![6,7,8], ![6,6,6], ![6,6,6], ![6,7,19], ![6,7,19],
    ![6,6,6], ![6,16,19], ![6,16,19], ![15,16,19], ![13,19,19],
    ![13,19,19], ![1,19,19], ![1,19,19], ![1,19,19], ![2,13,19],
    ![0,1,2], ![6,6,6]]
  let zones : Fin 27 → ℕ := ![
    1013332028807972768, 1080916751689977666, 1008861356545281796, 1008868018303803010,
    1008868018035367426, 233061333263450169, 126523826729139712, 576528043703584512,
    247698804203097856, 197032570604224569, 252215623726145026, 178174039960322109,
    532550697678798909, 67534871149568, 67546950733568, 271060693691138109,
    67274220504960, 67274220504960, 69422777648064, 273593677428822976,
    273593677428822976, 244038846885396541, 244038846885396541, 271060418879815741,
    273593682664357947, 252623825421467704, 271060693691138109]
  let S : Fin 27 → ℕ := ![
    11680916, 12876844, 12230636, 12214796, 11670204, 13453860, 11231420, 10261700,
    11342452, 11823812, 11206580, 12214988, 11812108, 11489340, 11782276, 12606452,
    11575452, 11672100, 12399332, 11666732, 11127708, 11765068, 11220476, 10686828,
    12058780, 10599636, 12150044]
  let M (i : Fin 27) (u v : Fin 20) := (edges i).testBit (20*u.val+v.val)
  let D (i : Fin 27) (z u : Fin 20) := ((ranks i) >>> (3*(20*z.val+u.val))) % 8
  let A (i : Fin 27) (j : Fin 3) (u : Fin 20) := (zones i).testBit (20*j.val+u.val)
  apply certificate_count M D X B A S
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel


open scoped Classical

/-- After removal of one terminal, connectivity forces an edge to the other. -/
lemma attachment (G : SimpleGraph (Fin 20)) (hc : TwoConnected G)
    (x y : Fin 20) (hxy : x ≠ y) (S : Finset (Fin 20))
    (hs : S.Nonempty) (hx : x ∉ S) (hy : y ∉ S)
    (cut : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) :
    ∃ u ∈ S, G.Adj x u := by
  by_contra! bad
  let H := G.induce {w | w ≠ y}
  have closed (a b : {w : Fin 20 | w ≠ y}) (p : H.Walk a b) :
      a.val ∈ S → b.val ∈ S := by
    induction p with
    | nil => exact id
    | @cons u v w huv _ ih =>
      intro hu
      have e : G.Adj u.val v.val := huv
      rcases cut u.val hu v.val e with hv | hv | hv
      · exact ih hv
      · exact (bad _ hu (hv ▸ e.symm)).elim
      · exact (v.property hv).elim
  obtain ⟨u,hu⟩ := hs
  have hne : u ≠ y := fun e => hy (e ▸ hu)
  obtain ⟨p⟩ := (hc.2 y) ⟨u,hne⟩ ⟨x,hxy⟩
  exact hx (closed _ _ p hu)

lemma boundary_edge_count (G : SimpleGraph (Fin 20)) (hd : G.IsRegularOfDegree 5)
    (x y : Fin 20) (S : Finset (Fin 20)) (u : Fin 20) (hu : u ∈ S)
    (cut : ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) :
    6 ≤ #S + ((if G.Adj x u then 1 else 0) + (if G.Adj y u then 1 else 0) : ℕ) := by
  let X := if G.Adj x u then ({x} : Finset (Fin 20)) else ∅
  let Y := if G.Adj y u then ({y} : Finset (Fin 20)) else ∅
  have hsub : G.neighborFinset u ⊆ S.erase u ∪ (X ∪ Y) := by
    intro v hv
    have h : G.Adj u v := by simpa using hv
    rw [mem_union, mem_union]
    rcases cut _ h with hS | rfl | rfl
    · exact .inl (mem_erase.mpr ⟨h.ne.symm,hS⟩)
    · exact .inr (.inl (by simp [X,h.symm]))
    · exact .inr (.inr (by simp [Y,h.symm]))
  have h := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le X Y) _))
  have hX : #X = (if G.Adj x u then 1 else 0 : ℕ) := by unfold X; split <;> simp
  have hY : #Y = (if G.Adj y u then 1 else 0 : ℕ) := by unfold Y; split <;> simp
  rw [card_neighborFinset_eq_degree, hd, card_erase_of_mem hu, hX, hY] at h
  have hp := card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
  omega

lemma piece_bounds (G : SimpleGraph (Fin 20)) (hc : TwoConnected G) (hd : G.IsRegularOfDegree 5)
    (x y : Fin 20) (hxy : x ≠ y) (S : Finset (Fin 20))
    (hs : S.Nonempty) (hx : x ∉ S) (hy : y ∉ S)
    (cut : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) :
    let b := ∑ u ∈ S, ((if G.Adj x u then 1 else 0) + (if G.Adj y u then 1 else 0) : ℕ)
    4 ≤ #S ∧ 2 ≤ b ∧ 6 * #S ≤ #S * #S + b := by
  dsimp only
  have hb := fun u hu => boundary_edge_count G hd x y S u hu (cut u hu)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := hs
    have := hb u hu
    split_ifs at this <;> omega
  · rw [sum_add_distrib]
    obtain ⟨u,hu,eu⟩ := attachment G hc x y hxy S hs hx hy cut
    obtain ⟨v,hv,ev⟩ := attachment G hc y x hxy.symm S hs hy hx
      (fun w hw a e => (cut w hw a e).imp_right Or.symm)
    have pos (a b : Fin 20) (hn : a ∈ S) (he : G.Adj b a) :
        1 ≤ ∑ w ∈ S, if G.Adj b w then 1 else 0 := by
      simpa only [if_pos he] using
        (single_le_sum (f := fun w => if G.Adj b w then (1:ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hn)
    exact Nat.add_le_add (pos _ _ hu eu) (pos _ _ hv ev)
  · have h := sum_le_sum (s := S) hb
    rw [sum_const, sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ 6] at h
    exact h

lemma size_arithmetic (a b c p q r : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hs : a+b+c = 18)
    (ht : p+q+r ≤ 10)
    (ha : 4 ≤ a ∧ 2 ≤ p ∧ 6*a ≤ a*a+p)
    (hb : 4 ≤ b ∧ 2 ≤ q ∧ 6*b ≤ b*b+q)
    (hc : 4 ≤ c ∧ 2 ≤ r ∧ 6*c ≤ c*c+r) :
    (a = 5 ∧ b = 6 ∧ c = 7) ∨ (a = 6 ∧ b = 6 ∧ c = 6) := by
  have h4 : a ≠ 4 := by intro e; subst a; omega
  have h5 : 6 ≤ b := by
    by_contra! h
    have e : a = 5 := by omega
    have e' : b = 5 := by omega
    subst a b
    omega
  omega

lemma split_sizes (G : SimpleGraph (Fin 20)) (hc : TwoConnected G) (hd : G.IsRegularOfDegree 5)
    (x y : Fin 20) (hxy : x ≠ y) (A B C : Finset (Fin 20))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcover : A ∪ B ∪ C = (univ.erase x).erase y)
    (hab : #A ≤ #B) (hbc : #B ≤ #C)
    (piece : ∀ S ∈ ({A,B,C} : Finset (Finset (Fin 20))), S.Nonempty ∧
      ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) :
    (#A = 5 ∧ #B = 6 ∧ #C = 7) ∨ (#A = 6 ∧ #B = 6 ∧ #C = 6) := by
  let w := fun u => ((if G.Adj x u then 1 else 0) + (if G.Adj y u then 1 else 0) : ℕ)
  have hdC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC,hBC⟩
  have hs : #A + #B + #C = 18 := by
    rw [← card_union_of_disjoint hAB, ← card_union_of_disjoint hdC, hcover,
      card_erase_of_mem (by simp [hxy.symm]), card_erase_of_mem (mem_univ x)]
    decide
  have ht : (∑ u ∈ A, w u) + (∑ u ∈ B, w u) + (∑ u ∈ C, w u) ≤ 10 := by
    rw [← sum_union hAB, ← sum_union hdC]
    refine le_trans (sum_le_sum_of_subset (subset_univ _)) ?_
    have deg (u : Fin 20) : (∑ v, if G.Adj u v then 1 else 0 : ℕ) = 5 := by
      rw [← card_filter, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hd]
    unfold w
    rw [sum_add_distrib, deg, deg]
  have one (S : Finset (Fin 20)) (hS : S ∈ ({A,B,C} : Finset (Finset (Fin 20)))) :
      4 ≤ #S ∧ 2 ≤ ∑ u ∈ S, w u ∧ 6*#S ≤ #S * #S + ∑ u ∈ S, w u := by
    have hsub : S ⊆ (univ.erase x).erase y := by
      rw [← hcover]
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> grind
    exact piece_bounds G hc hd x y hxy S (piece _ hS).1
      (fun h => by simpa using hsub h) (fun h => by simpa using hsub h) (piece _ hS).2
  exact size_arithmetic _ _ _ _ _ _ hab hbc hs ht
    (one A (by simp)) (one B (by simp)) (one C (by simp))

/-- An atlas for the 5+6+7 cuts. -/
def H1 : Prop :=
  ∃ F : Fin 7 → SimpleGraph (Fin 20), ∀ G : SimpleGraph (Fin 20),
    TwoConnected G → G.IsRegularOfDegree 5 →
    (∃ (x y : Fin 20) (A B C : Finset (Fin 20)), x ≠ y ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = (univ.erase x).erase y ∧ #A = 5 ∧ #B = 6 ∧ #C = 7 ∧
      ∀ S ∈ ({A,B,C} : Finset (Finset (Fin 20))),
        ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) →
    ∃ i, Nonempty (G ≃g F i)

/-- An atlas for the equal-size cuts. -/
def H2 : Prop :=
  ∃ F : Fin 18 → SimpleGraph (Fin 20), ∀ G : SimpleGraph (Fin 20),
    TwoConnected G → G.IsRegularOfDegree 5 →
    (∃ (x y : Fin 20) (A B C : Finset (Fin 20)), x ≠ y ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = (univ.erase x).erase y ∧ #A = 6 ∧ #B = 6 ∧ #C = 6 ∧
      ∀ S ∈ ({A,B,C} : Finset (Finset (Fin 20))),
        ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) →
    ∃ i, Nonempty (G ≃g F i)

/-- Graphs with a two-vertex cut but no partition into three regions. -/
def H3 : Prop :=
  ∃ F : Fin 2 → SimpleGraph (Fin 20), ∀ G : SimpleGraph (Fin 20),
    Eligible G →
    (∃ x y : Fin 20, x ≠ y ∧ ¬ (G.induce {w | w ≠ x ∧ w ≠ y}).Connected) →
    ¬ (∃ (x y : Fin 20) (A B C : Finset (Fin 20)), x ≠ y ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = (univ.erase x).erase y ∧ #A ≤ #B ∧ #B ≤ #C ∧
      ∀ S ∈ ({A,B,C} : Finset (Finset (Fin 20))), S.Nonempty ∧
        ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y) →
    ∃ i, Nonempty (G ≃g F i)

/-- The case where every two-vertex deletion is connected. -/
def H4 : Prop :=
  ∀ G : SimpleGraph (Fin 20), TwoConnected G → G.IsRegularOfDegree 5 →
    (∀ x y : Fin 20, x ≠ y → (G.induce {w | w ≠ x ∧ w ≠ y}).Connected) →
    G.IsHamiltonian

lemma bound_by_representatives {I : Type} [Finite I] (F : I → SimpleGraph (Fin 20))
    (cover : ∀ G : SimpleGraph (Fin 20), Eligible G → ∃ i, Nonempty (G ≃g F i)) :
    Nat.card (Quotient upToIso) ≤ Nat.card I := by
  classical
  choose idx hidx using fun q : Quotient upToIso => cover q.out.val q.out.property
  apply Nat.card_le_card_of_injective idx
  intro q r h
  obtain ⟨e⟩ := hidx q
  obtain ⟨f⟩ := hidx r
  rw [h] at e
  have he : Quotient.mk upToIso q.out = Quotient.mk upToIso r.out :=
    Quotient.sound (show Nonempty (q.out.val ≃g r.out.val) from ⟨f.symm.comp e⟩)
  simpa using he

lemma census_upper (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    Nat.card (Quotient upToIso) ≤ 27 := by
  obtain ⟨F,hF⟩ := h1
  obtain ⟨L,hL⟩ := h2
  obtain ⟨R,hR⟩ := h3
  let models : Fin 7 ⊕ Fin 18 ⊕ Fin 2 → SimpleGraph (Fin 20) :=
    Sum.elim F (Sum.elim L R)
  have hcard : Nat.card (Fin 7 ⊕ Fin 18 ⊕ Fin 2) = 27 := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [← hcard]
  apply bound_by_representatives models
  intro G he
  obtain ⟨hc,hd,hn⟩ := he
  by_cases hs : ∃ (x y : Fin 20) (A B C : Finset (Fin 20)), x ≠ y ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = (univ.erase x).erase y ∧ #A ≤ #B ∧ #B ≤ #C ∧
      ∀ S ∈ ({A,B,C} : Finset (Finset (Fin 20))), S.Nonempty ∧
        ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v = x ∨ v = y
  · obtain ⟨x,y,A,B,C,hxy,hAB,hAC,hBC,hcvr,hab,hbc,hp⟩ := hs
    rcases split_sizes G hc hd x y hxy A B C hAB hAC hBC hcvr hab hbc hp with
      ⟨ha,hb,hc'⟩ | ⟨ha,hb,hc'⟩
    · obtain ⟨i,hi⟩ := hF G hc hd
        ⟨x,y,A,B,C,hxy,hAB,hAC,hBC,hcvr,ha,hb,hc',fun S h => (hp S h).2⟩
      exact ⟨.inl i,hi⟩
    · obtain ⟨i,hi⟩ := hL G hc hd
        ⟨x,y,A,B,C,hxy,hAB,hAC,hBC,hcvr,ha,hb,hc',fun S h => (hp S h).2⟩
      exact ⟨.inr (.inl i),hi⟩
  · have hdis : ∃ x y : Fin 20, x ≠ y ∧ ¬ (G.induce {w | w ≠ x ∧ w ≠ y}).Connected := by
      by_contra! no
      exact hn (h4 G hc hd no)
    obtain ⟨i,hi⟩ := hR G ⟨hc,hd,hn⟩ hdis hs
    exact ⟨.inr (.inr i),hi⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_450436.main := by
  intro h1 h2 h3 h4
  exact le_antisymm (census_upper h1 h2 h3 h4) census_lower


end OMA.R_mo_450436_R1
