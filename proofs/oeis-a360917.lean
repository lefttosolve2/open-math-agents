import OMAStatements.S_oeis_a360917

/-!
Proof for OEIS A360917 (longest induced path in the 4 x n grid).

Upper bound: a column-by-column transfer argument. An induced path gives column masks in which
no cell has three neighbours in the path, no 2 x 2 block is full, and some cell (the first vertex of
the path) has at most one neighbour. A finite table of potentials (computed outside, checked here by
the kernel) bounds the number of cells of every such sequence of masks by the formula; the table is
periodic with period 3 from column 7 on.

Lower bound: explicit paths. A body family of width 3 + 3m with both path ends in its first column
is built by prepending a fixed 6-column gadget; caps of width 2 and 4 handle the other residues
of n modulo 3, and n = 1, 2, 4 are given directly.
-/

namespace A360917P

open OMA.S_oeis_a360917

def bt (m r : ℕ) : ℕ := m / 2 ^ r % 2

def pop (m : ℕ) : ℕ := bt m 0 + bt m 1 + bt m 2 + bt m 3

def nsum (a c b r : ℕ) : ℕ :=
  bt a r + bt c r + bt b (r + 1) + (if r = 0 then 0 else bt b (r - 1))

def degRow (a b c r : ℕ) : Bool := bt b r == 0 || decide (nsum a c b r ≤ 2)

def degOK (a b c : ℕ) : Bool :=
  degRow a b c 0 && degRow a b c 1 && degRow a b c 2 && degRow a b c 3

def blockRow (a b r : ℕ) : Bool := bt a r * bt a (r + 1) * bt b r * bt b (r + 1) == 0

def blockOK (a b : ℕ) : Bool := blockRow a b 0 && blockRow a b 1 && blockRow a b 2

def allowed (a b c : ℕ) : Bool := degOK a b c && blockOK a b && blockOK b c

def endpRow (a b c r : ℕ) : Bool := bt b r == 1 && decide (nsum a c b r ≤ 1)

def endp (a b c : ℕ) : Bool :=
  endpRow a b c 0 || endpRow a b c 1 || endpRow a b c 2 || endpRow a b c 3

def tbl : ℕ → ℕ
  | 0 => 7141819098340182886973555017161510216341129217
  | 1 => 2637953045489632472142799925242534651816770421478636343838309835021315183158969193010096770952333733797078549116425851829233152453070416473517047423782064519891377054497977510115951277157076023869870410868546344445256345087115386547006022380587767864891248631895296719731232420253631231776249335977155428485519569760187582897471712307998443572097015143450733350022667756856382885849336489567132751542122267183427041951546917528350534079581262431420816676959021965977839522386918428633855656889206284661140385025619685311847019113957691008312913249437611928086593774949968853328883079226890910433823200510039117546005805669417310071270946924051690522629622325135024101943139342175654256036685289903771577032176205192691001332843704185383366866457593857
  | 2 => 2649422406556978700282560709527387663758934187507912250333102161003615171613732180387683504525473694350886947640309595875302217936913386933726879786146972209771821199232004562363724517681846768854240601403091648802617124103139001833125730243925502642195076786045492130375798195630440676576675176817150809746681687817964242174914382735354605735474570352937557183357273754157733175301848682280339446063044080880646337331998138023997551458582924306345411812670094213326360940584610454587426388767317082631267838170000493614755185412822604649644549120212060466189297417524938962577368334092626069852138204547712207418596207308502646349916997921716566430033952436643100510261846870115895232775954163480108889354133578700549935623124586606100775663604795553
  | 3 => 131886182913414277378997435324249731576105050799376025800243078587847381292194354442120052253325419525708113264029964310266285071240254475542007914137899528709693445256966972264154583158962383807499320262065098367220945489671020670738155258034705227742323727787435989328468686874355901073341784746200967805182891312297340883425555896708203838443014764114526518161730101147260432451044073655414430388468371523683906633059176932629070536466677877333862290580183347226682802972294673198425998362543266685525265375128527899612647560857755676091445603620634832236618219558077529731973285898800951883189593084518642555499119909531330939602283986653020264393106811443046612546140933554868225810809734779592672826744824496443131025976653470619811500698324175073
  | 4 => 155398373101474045065487108060212079997244150433163401718485178232397847461464828628668482729390688276433734596413594535041954761800059112306164540900082076889805704030079806808754935933436509610689864457655318390886424320527596474128627402459268570724506885501212167002347471328185067165049133941058384414712971677710616346400994437687290787554574405139585649292917518088263588854797826475374191475552605013206451577075565576085181310029005909549190212775454997275491416748556958531045282324825909523705014894348501673006930999104594294639579085067352594303509427461950655432491299346189777404507412558005922340791731838682212498037816510418269041080288149201442171597887561970400955404776790108114171977625192531415830345104273741516469738672021156171
  | 5 => 194336853925114489599941953286636338555761814148793276925146510449067944170915249400897681675180322734877767310032476828955532459514831262620939068234257281231046636771256874273299141628411627376806328958979825418235083182812814074136795943980201995357080096660531669551802529995708387436296815445796188285815960003916292126966627848025039925317272685771495392916549777225655007299276364354411863742085683595114267209013358683468323134937860657396920549598413940173529401777359537227873109036397153756200847137690046573941303346955232195232970844056355634074516637127205008613112877513101640921813403562931925588041548877725105301765666862395949933363132214969176054958484486461478253154039477378205553522405739797381245964333115443847542759280708336013
  | 6 => 218594552582551762115515454021951749267883516702672921992371054322985499801962032947577037481102911025454871917485087157647849764176389630837229462241665195963785813821489518235330679870182359485270506783799364450340682633828032717082865814155738446353062826481921146129587986476019228461933745627287069336605276014937542678790385091250133714945000615850732770765944264875555137539486311932232718267906451156127950086249136987620616534864363077258285482511314125873544712666756738684176825115440626904217650171849148949787699376741733384112623968154419529807231926182150726705817698645309829247752557502469079959165278373245905948498038449618715315824728400418243043412953491647139508131372232890721600107978691263851741354960865516492167068113682579951
  | 7 => 254585407611884226018054269585436803541318438618861135326914729325567428733178221343964904959285573600128062051806769907771998441105061188355117592790151252976729274525372965515526433133104613541063864498225003122587127631461953276005252919117793729826545027453745070185252240748753350394841050065668391930920309315452550682205786073681055946118479414910784850618451195338627649272220897652007219115933346422761616883871884253821638667233980894597666269934105299194627660553253765038424526087242348586204344197745785006934587456995028694261011339067415477486845169039044945854576321455399652974493798221690411632839077532535312070481639736614031466415947104854152413239458917558094343215403590424746664339911089575781635975232125784067746764265917893201
  | 8 => 290587732002284036148732845904152059417277608123359619687447716533181424647120745491473872507894094484356651736541581824427933999395912170835752274168668155952516872784198261668566508115893791926813413188193324149772129324065961837262685637817720157399740135833594279107073104986520292539177333342275380527475776622291306554332700122377040506392474331293978355632696351790490168945366000541824979005192349238716892050698787348763607370123907147371450944273663566242470679206261966707490562420151412271489359331172180506132088675613150196831906996314189451313113257220442787761826625326655497703149280631204882037482853781178812279646890000231440506727024008342451022632261764123912631315615894874980430200342800262805784125151949671359730682684511050421
  | _ => 327324095500994004880355489456909990798835876399532436571373603079460600726383061481425903904182887252273220124345045629898219852607765574713413251055616080472432919361588083865349515381041066124351365216774129630223594124343869748457453756737946257188110507421588607085785022821205423020861775540640336375130564621426644168418276080554883136038792491483173958072789356441943416340234565875239641790262477707359961628918129656999537085969159721795836106835334506518207373692381836909813116351471862369755456212257073409909610093834143369649828326360265418985806506542230523998767262045772487445656033586667028513408830085550932898007931867928539399851222609375232366585632631063657899013554759334606955774639892541397532004962398764871593967152429556471

def V (t a b : ℕ) (e : Bool) : ℕ := tbl t / 32 ^ ((a * 16 + b) * 2 + e.toNat) % 32

def nx (t : ℕ) : ℕ := if t = 9 then 7 else t + 1

def bon (t : ℕ) : ℕ := if t = 9 then 8 else 0

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allBelow n f && f n

theorem allBelow_iff (n : ℕ) (f : ℕ → Bool) : allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h1 i h
      · subst h; exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

def stepOK (t a b c : ℕ) (e : Bool) : Bool :=
  V t a b e == 0 ||
    (V (nx t) b c (e || endp a b c) != 0 &&
      decide (V t a b e + pop c ≤ V (nx t) b c (e || endp a b c) + bon t))

def chkStep : Bool :=
  allBelow 10 fun t => allBelow 16 fun a => allBelow 16 fun b => allBelow 16 fun c =>
    !allowed a b c || (stepOK t a b c false && stepOK t a b c true)

def finOK (t a b : ℕ) (e : Bool) : Bool :=
  !(allowed a b 0 && (e || endp a b 0)) || V t a b e == 0 ||
    decide (V t a b e ≤ conjecturedT4 (t + 1) + 1)

def chkFin : Bool :=
  allBelow 10 fun t => allBelow 16 fun a => allBelow 16 fun b =>
    finOK t a b false && finOK t a b true

def chkInit : Bool := allBelow 16 fun b => V 0 0 b false == pop b + 1

theorem chkFin_ok : chkFin = true := by decide +kernel

theorem chkInit_ok : chkInit = true := by decide +kernel

theorem chkStep_ok : chkStep = true := by decide +kernel

theorem step_sound (t a b c : ℕ) (e : Bool) (ht : t < 10) (ha : a < 16) (hb : b < 16)
    (hc : c < 16) (hal : allowed a b c = true) (hv : V t a b e ≠ 0) :
    V (nx t) b c (e || endp a b c) ≠ 0 ∧
      V t a b e + pop c ≤ V (nx t) b c (e || endp a b c) + bon t := by
  have h := chkStep_ok
  unfold chkStep at h
  rw [allBelow_iff] at h
  have h1 := h t ht
  rw [allBelow_iff] at h1
  have h2 := h1 a ha
  rw [allBelow_iff] at h2
  have h3 := h2 b hb
  rw [allBelow_iff] at h3
  have h4 := h3 c hc
  rw [hal] at h4
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h4
  have key : stepOK t a b c e = true := by
    cases e
    · exact h4.1
    · exact h4.2
  simp only [stepOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at key
  rcases key with h5 | ⟨h5, h6⟩
  · exact absurd h5 hv
  · exact ⟨h5, h6⟩

theorem fin_sound (t a b : ℕ) (e : Bool) (ht : t < 10) (ha : a < 16) (hb : b < 16)
    (hal : allowed a b 0 = true) (hep : (e || endp a b 0) = true) (hv : V t a b e ≠ 0) :
    V t a b e ≤ conjecturedT4 (t + 1) + 1 := by
  have h := chkFin_ok
  unfold chkFin at h
  rw [allBelow_iff] at h
  have h1 := h t ht
  rw [allBelow_iff] at h1
  have h2 := h1 a ha
  rw [allBelow_iff] at h2
  have h3 := h2 b hb
  simp only [Bool.and_eq_true] at h3
  have key : finOK t a b e = true := by
    cases e
    · exact h3.1
    · exact h3.2
  unfold finOK at key
  rw [hal, hep] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at key
  rcases key with h5 | h5
  · exact absurd h5 hv
  · exact h5

theorem init_sound (b : ℕ) (hb : b < 16) : V 0 0 b false = pop b + 1 := by
  have h := chkInit_ok
  unfold chkInit at h
  rw [allBelow_iff] at h
  have := h b hb
  simpa using this

def Ef (d : ℕ → ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => Ef d k || endp (d k) (d (k + 1)) (d (k + 2))

theorem Ef_of (d : ℕ → ℕ) (j : ℕ) (h : endp (d j) (d (j + 1)) (d (j + 2)) = true) :
    ∀ k, j < k → Ef d k = true := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · simp [Ef, ih h']
    · subst h'; simp [Ef, h]

def idx (k : ℕ) : ℕ := if k ≤ 9 then k else 7 + (k - 7) % 3

def off (k : ℕ) : ℕ := if k ≤ 9 then 0 else 8 * ((k - 7) / 3)

theorem idx_lt (k : ℕ) : idx k < 10 := by
  unfold idx; split_ifs <;> omega

theorem idx_succ (k : ℕ) : idx (k + 1) = nx (idx k) ∧ off (k + 1) = off k + bon (idx k) := by
  unfold idx off nx bon
  split_ifs <;> omega

theorem dp_inv (d : ℕ → ℕ) (hlt : ∀ j, d j < 16) (h0 : d 0 = 0)
    (hal : ∀ j, allowed (d j) (d (j + 1)) (d (j + 2)) = true) (k : ℕ) :
    V (idx k) (d k) (d (k + 1)) (Ef d k) ≠ 0 ∧
      (∑ j ∈ Finset.range (k + 1), pop (d (j + 1))) + 1 ≤
        V (idx k) (d k) (d (k + 1)) (Ef d k) + off k := by
  induction k with
  | zero =>
    have hi : idx 0 = 0 := rfl
    have ho : off 0 = 0 := rfl
    have he : Ef d 0 = false := rfl
    simp only [zero_add, Finset.sum_range_one]
    rw [hi, ho, he, h0, init_sound (d 1) (hlt 1)]
    omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := idx_succ k
    have hs := step_sound (idx k) (d k) (d (k + 1)) (d (k + 2)) (Ef d k) (idx_lt k)
      (hlt _) (hlt _) (hlt _) (hal k) ih.1
    have hE : Ef d (k + 1) = (Ef d k || endp (d k) (d (k + 1)) (d (k + 2))) := rfl
    have hk2 : k + 1 + 1 = k + 2 := rfl
    rw [h1, h2, hE, Finset.sum_range_succ, hk2]
    refine ⟨hs.1, ?_⟩
    have := ih.2
    have := hs.2
    omega

theorem dp_bound (d : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) (hlt : ∀ j, d j < 16) (h0 : d 0 = 0)
    (hal : ∀ j, allowed (d j) (d (j + 1)) (d (j + 2)) = true) (hend : d (n + 1) = 0)
    (hep : ∃ j, j < n ∧ endp (d j) (d (j + 1)) (d (j + 2)) = true) :
    ∑ j ∈ Finset.range n, pop (d (j + 1)) ≤ conjecturedT4 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, hjE⟩ := hep
  have hinv := dp_inv d hlt h0 hal k
  have hend2 : d (k + 2) = 0 := hend
  have hE : Ef d (k + 1) = true := Ef_of d j hjE (k + 1) hj
  have hE' : (Ef d k || endp (d k) (d (k + 1)) 0) = true := by
    have h5 : Ef d (k + 1) = (Ef d k || endp (d k) (d (k + 1)) (d (k + 2))) := rfl
    rw [h5, hend2] at hE
    exact hE
  have hal' : allowed (d k) (d (k + 1)) 0 = true := by
    have h5 := hal k
    rw [hend2] at h5
    exact h5
  have hfin := fin_sound (idx k) (d k) (d (k + 1)) (Ef d k) (idx_lt k) (hlt _) (hlt _) hal'
    hE' hinv.1
  have hf : conjecturedT4 (idx k + 1) + off k = conjecturedT4 (k + 1) := by
    unfold conjecturedT4 idx off
    split_ifs <;> omega
  have := hinv.2
  omega


def nadj (v w : ℕ × ℕ) : Prop :=
  (v.1 = w.1 ∧ (v.2 + 1 = w.2 ∨ w.2 + 1 = v.2)) ∨ (v.2 = w.2 ∧ (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1))

instance (v w : ℕ × ℕ) : Decidable (nadj v w) := by unfold nadj; infer_instance

section path

open Classical

variable {n L : ℕ} (p : Fin L → Fin 4 × Fin n)

def Pc (r j : ℕ) : Prop := ∃ i : Fin L, (p i).1.val = r ∧ (p i).2.val + 1 = j

theorem pc_adj (hp : IsInducedPath p) {i i' : Fin L} {r j r' j' : ℕ}
    (h1 : (p i).1.val = r) (h2 : (p i).2.val + 1 = j)
    (h1' : (p i').1.val = r') (h2' : (p i').2.val + 1 = j')
    (had : nadj (r, j) (r', j')) : i.val + 1 = i'.val ∨ i'.val + 1 = i.val := by
  apply (hp.2 i i').mp
  unfold gridAdj
  unfold nadj at had
  dsimp only at had
  rcases had with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; exact ⟨Fin.ext (by omega), by omega⟩
  · right; exact ⟨Fin.ext (by omega), by omega⟩

theorem pc_ne {i i' : Fin L} {r j r' j' : ℕ}
    (h1 : (p i).1.val = r) (h2 : (p i).2.val + 1 = j)
    (h1' : (p i').1.val = r') (h2' : (p i').2.val + 1 = j')
    (hne : r ≠ r' ∨ j ≠ j') : i.val ≠ i'.val := by
  intro h
  have : i = i' := Fin.ext h
  subst this
  omega

theorem no_three (hp : IsInducedPath p) {r0 j0 r1 j1 r2 j2 r3 j3 : ℕ}
    (h0 : Pc p r0 j0) (h1 : Pc p r1 j1) (h2 : Pc p r2 j2) (h3 : Pc p r3 j3)
    (a1 : nadj (r0, j0) (r1, j1)) (a2 : nadj (r0, j0) (r2, j2)) (a3 : nadj (r0, j0) (r3, j3))
    (n12 : r1 ≠ r2 ∨ j1 ≠ j2) (n13 : r1 ≠ r3 ∨ j1 ≠ j3) (n23 : r2 ≠ r3 ∨ j2 ≠ j3) : False := by
  obtain ⟨i0, x0, y0⟩ := h0
  obtain ⟨i1, x1, y1⟩ := h1
  obtain ⟨i2, x2, y2⟩ := h2
  obtain ⟨i3, x3, y3⟩ := h3
  have e1 := pc_adj p hp x0 y0 x1 y1 a1
  have e2 := pc_adj p hp x0 y0 x2 y2 a2
  have e3 := pc_adj p hp x0 y0 x3 y3 a3
  have d12 := pc_ne p x1 y1 x2 y2 n12
  have d13 := pc_ne p x1 y1 x3 y3 n13
  have d23 := pc_ne p x2 y2 x3 y3 n23
  omega

theorem no_square (hp : IsInducedPath p) {r j : ℕ}
    (h1 : Pc p r j) (h2 : Pc p (r + 1) j) (h3 : Pc p (r + 1) (j + 1)) (h4 : Pc p r (j + 1)) :
    False := by
  obtain ⟨i1, x1, y1⟩ := h1
  obtain ⟨i2, x2, y2⟩ := h2
  obtain ⟨i3, x3, y3⟩ := h3
  obtain ⟨i4, x4, y4⟩ := h4
  have e12 := pc_adj p hp x1 y1 x2 y2 (by unfold nadj; dsimp only; omega)
  have e23 := pc_adj p hp x2 y2 x3 y3 (by unfold nadj; dsimp only; omega)
  have e34 := pc_adj p hp x3 y3 x4 y4 (by unfold nadj; dsimp only; omega)
  have e41 := pc_adj p hp x4 y4 x1 y1 (by unfold nadj; dsimp only; omega)
  have d13 := pc_ne p x1 y1 x3 y3 (by omega)
  have d24 := pc_ne p x2 y2 x4 y4 (by omega)
  omega

theorem no_two_end (hp : IsInducedPath p) {i0 : Fin L} (hi0 : i0.val = 0)
    {r0 j0 r1 j1 r2 j2 : ℕ} (x0 : (p i0).1.val = r0) (y0 : (p i0).2.val + 1 = j0)
    (h1 : Pc p r1 j1) (h2 : Pc p r2 j2)
    (a1 : nadj (r0, j0) (r1, j1)) (a2 : nadj (r0, j0) (r2, j2)) (n12 : r1 ≠ r2 ∨ j1 ≠ j2) :
    False := by
  obtain ⟨i1, x1, y1⟩ := h1
  obtain ⟨i2, x2, y2⟩ := h2
  have e1 := pc_adj p hp x0 y0 x1 y1 a1
  have e2 := pc_adj p hp x0 y0 x2 y2 a2
  have d := pc_ne p x1 y1 x2 y2 n12
  omega

theorem deg_le (hp : IsInducedPath p) (r j : ℕ) (hc : Pc p r (j + 1)) :
    (if Pc p r j then 1 else 0) + (if Pc p r (j + 2) then 1 else 0) +
      (if Pc p (r + 1) (j + 1) then 1 else 0) +
      (if r = 0 then 0 else if Pc p (r - 1) (j + 1) then 1 else 0) ≤ 2 := by
  have t1 : ¬ (Pc p r j ∧ Pc p r (j + 2) ∧ Pc p (r + 1) (j + 1)) := fun ⟨a, b, c⟩ =>
    no_three p hp hc a b c (by unfold nadj; dsimp only; omega) (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega) (by omega) (by omega)
  have t2 : ¬ (Pc p r j ∧ Pc p r (j + 2) ∧ r ≠ 0 ∧ Pc p (r - 1) (j + 1)) := fun ⟨a, b, hr, c⟩ =>
    no_three p hp hc a b c (by unfold nadj; dsimp only; omega) (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega) (by omega) (by omega)
  have t3 : ¬ (Pc p r j ∧ Pc p (r + 1) (j + 1) ∧ r ≠ 0 ∧ Pc p (r - 1) (j + 1)) :=
    fun ⟨a, b, hr, c⟩ =>
    no_three p hp hc a b c (by unfold nadj; dsimp only; omega) (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega) (by omega) (by omega)
  have t4 : ¬ (Pc p r (j + 2) ∧ Pc p (r + 1) (j + 1) ∧ r ≠ 0 ∧ Pc p (r - 1) (j + 1)) :=
    fun ⟨a, b, hr, c⟩ =>
    no_three p hp hc a b c (by unfold nadj; dsimp only; omega) (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega) (by omega) (by omega)
  by_cases hA : Pc p r j <;> by_cases hB : Pc p r (j + 2) <;> by_cases hC : Pc p (r + 1) (j + 1) <;>
    by_cases hr : r = 0 <;> by_cases hD : Pc p (r - 1) (j + 1) <;> simp_all

theorem end_le (hp : IsInducedPath p) {i0 : Fin L} (hi0 : i0.val = 0) (r j : ℕ)
    (x0 : (p i0).1.val = r) (y0 : (p i0).2.val + 1 = j + 1) :
    (if Pc p r j then 1 else 0) + (if Pc p r (j + 2) then 1 else 0) +
      (if Pc p (r + 1) (j + 1) then 1 else 0) +
      (if r = 0 then 0 else if Pc p (r - 1) (j + 1) then 1 else 0) ≤ 1 := by
  have tAB : ¬ (Pc p r j ∧ Pc p r (j + 2)) := fun ⟨a, b⟩ =>
    no_two_end p hp hi0 x0 y0 a b (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega)
  have tAC : ¬ (Pc p r j ∧ Pc p (r + 1) (j + 1)) := fun ⟨a, b⟩ =>
    no_two_end p hp hi0 x0 y0 a b (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega)
  have tBC : ¬ (Pc p r (j + 2) ∧ Pc p (r + 1) (j + 1)) := fun ⟨a, b⟩ =>
    no_two_end p hp hi0 x0 y0 a b (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega)
  have tAD : ¬ (Pc p r j ∧ r ≠ 0 ∧ Pc p (r - 1) (j + 1)) := fun ⟨a, hr, b⟩ =>
    no_two_end p hp hi0 x0 y0 a b (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega)
  have tBD : ¬ (Pc p r (j + 2) ∧ r ≠ 0 ∧ Pc p (r - 1) (j + 1)) := fun ⟨a, hr, b⟩ =>
    no_two_end p hp hi0 x0 y0 a b (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega)
  have tCD : ¬ (Pc p (r + 1) (j + 1) ∧ r ≠ 0 ∧ Pc p (r - 1) (j + 1)) := fun ⟨a, hr, b⟩ =>
    no_two_end p hp hi0 x0 y0 a b (by unfold nadj; dsimp only; omega)
      (by unfold nadj; dsimp only; omega) (by omega)
  by_cases hA : Pc p r j <;> by_cases hB : Pc p r (j + 2) <;> by_cases hC : Pc p (r + 1) (j + 1) <;>
    by_cases hr : r = 0 <;> by_cases hD : Pc p (r - 1) (j + 1) <;> simp_all

noncomputable def dm (j : ℕ) : ℕ :=
  (if Pc p 0 j then 1 else 0) + (if Pc p 1 j then 2 else 0) + (if Pc p 2 j then 4 else 0) +
    (if Pc p 3 j then 8 else 0)

theorem pc_row (r j : ℕ) (h : Pc p r j) : r < 4 := by
  obtain ⟨i, hi, _⟩ := h
  rw [← hi]
  exact (p i).1.isLt

theorem dm_lt (j : ℕ) : dm p j < 16 := by
  unfold dm
  split_ifs <;> omega

theorem bt_dm (r j : ℕ) : bt (dm p j) r = if Pc p r j then 1 else 0 := by
  by_cases hr : r < 4
  · unfold dm
    by_cases h0 : Pc p 0 j <;> by_cases h1 : Pc p 1 j <;> by_cases h2 : Pc p 2 j <;>
      by_cases h3 : Pc p 3 j <;> interval_cases r <;> simp [h0, h1, h2, h3, bt]
  · have hn : ¬ Pc p r j := fun h => hr (pc_row p r j h)
    rw [if_neg hn]
    unfold bt
    have h16 : dm p j < 2 ^ r := lt_of_lt_of_le (dm_lt p j) (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt h16]

theorem pc_zero (r : ℕ) : ¬ Pc p r 0 := fun ⟨i, _, h⟩ => by omega

theorem pc_big (r : ℕ) : ¬ Pc p r (n + 1) := fun ⟨i, _, h⟩ => by
  have := (p i).2.isLt
  omega

theorem dm_zero : dm p 0 = 0 := by
  unfold dm
  simp [pc_zero]

theorem dm_big : dm p (n + 1) = 0 := by
  unfold dm
  simp [pc_big]

theorem degRow_dm (hp : IsInducedPath p) (r j : ℕ) :
    degRow (dm p j) (dm p (j + 1)) (dm p (j + 2)) r = true := by
  unfold degRow nsum
  simp only [bt_dm]
  by_cases hc : Pc p r (j + 1)
  · have := deg_le p hp r j hc
    simp only [hc, if_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    right
    exact this
  · simp [hc]

theorem blockRow_dm (hp : IsInducedPath p) (r j : ℕ) :
    blockRow (dm p j) (dm p (j + 1)) r = true := by
  unfold blockRow
  simp only [bt_dm]
  have t : ¬ (Pc p r j ∧ Pc p (r + 1) j ∧ Pc p r (j + 1) ∧ Pc p (r + 1) (j + 1)) :=
    fun ⟨a, b, c, d⟩ => no_square p hp a b d c
  by_cases h1 : Pc p r j <;> by_cases h2 : Pc p (r + 1) j <;> by_cases h3 : Pc p r (j + 1) <;>
    by_cases h4 : Pc p (r + 1) (j + 1) <;> simp_all

theorem allowed_dm (hp : IsInducedPath p) (j : ℕ) :
    allowed (dm p j) (dm p (j + 1)) (dm p (j + 2)) = true := by
  have d0 := degRow_dm p hp 0 j
  have d1 := degRow_dm p hp 1 j
  have d2 := degRow_dm p hp 2 j
  have d3 := degRow_dm p hp 3 j
  have b0 := blockRow_dm p hp 0 j
  have b1 := blockRow_dm p hp 1 j
  have b2 := blockRow_dm p hp 2 j
  have c0 : blockRow (dm p (j + 1)) (dm p (j + 2)) 0 = true := blockRow_dm p hp 0 (j + 1)
  have c1 : blockRow (dm p (j + 1)) (dm p (j + 2)) 1 = true := blockRow_dm p hp 1 (j + 1)
  have c2 : blockRow (dm p (j + 1)) (dm p (j + 2)) 2 = true := blockRow_dm p hp 2 (j + 1)
  unfold allowed degOK blockOK
  rw [d0, d1, d2, d3, b0, b1, b2, c0, c1, c2]
  rfl

theorem endp_dm (hp : IsInducedPath p) (hL : 0 < L) :
    ∃ j, j < n ∧ endp (dm p j) (dm p (j + 1)) (dm p (j + 2)) = true := by
  let i0 : Fin L := ⟨0, hL⟩
  have hi0 : i0.val = 0 := rfl
  obtain ⟨r, hr⟩ : ∃ r, (p i0).1.val = r := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (p i0).2.val = j := ⟨_, rfl⟩
  have hjn : j < n := by rw [← hj]; exact (p i0).2.isLt
  have hr4 : r < 4 := by rw [← hr]; exact (p i0).1.isLt
  refine ⟨j, hjn, ?_⟩
  have hrow : endpRow (dm p j) (dm p (j + 1)) (dm p (j + 2)) r = true := by
    unfold endpRow nsum
    simp only [bt_dm]
    have hc : Pc p r (j + 1) := ⟨i0, hr, by rw [hj]⟩
    have := end_le p hp hi0 r j hr (by rw [hj])
    simp only [hc, if_true, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact this
  unfold endp
  interval_cases r <;> simp [hrow]

theorem fiber_card (hp : IsInducedPath p) (v : Fin 4 × Fin n) :
    (Finset.univ.filter (fun i => p i = v)).card = if ∃ i, p i = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      exact hp.1 (hx.trans hi.symm)
    · intro hx
      rw [hx, hi]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact h ⟨x, hx⟩

theorem pc_iff (r : Fin 4) (c : Fin n) : (∃ i, p i = (r, c)) ↔ Pc p r.val (c.val + 1) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi], by rw [hi]⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, Prod.ext (Fin.ext h1) (Fin.ext (by dsimp only; omega))⟩

theorem card_eq (hp : IsInducedPath p) : L = ∑ c ∈ Finset.range n, pop (dm p (c + 1)) := by
  suffices h2 : (Finset.univ : Finset (Fin L)).card = ∑ c ∈ Finset.range n, pop (dm p (c + 1)) by
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := Finset.univ)
    (fun i _ => Finset.mem_univ (p i))]
  simp only [fiber_card p hp]
  rw [Fintype.sum_prod_type_right]
  rw [← Fin.sum_univ_eq_sum_range (fun c => pop (dm p (c + 1))) n]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fin.sum_univ_four]
  unfold pop
  rw [bt_dm, bt_dm, bt_dm, bt_dm]
  congr 1
  · congr 1
    · congr 1
      · exact if_congr (pc_iff p 0 c) rfl rfl
      · exact if_congr (pc_iff p 1 c) rfl rfl
    · exact if_congr (pc_iff p 2 c) rfl rfl
  · exact if_congr (pc_iff p 3 c) rfl rfl

theorem upper (hn : 1 ≤ n) (hp : IsInducedPath p) : L ≤ conjecturedT4 n := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · omega
  rw [card_eq p hp]
  exact dp_bound (dm p) n hn (dm_lt p) (dm_zero p) (allowed_dm p hp) (dm_big p) (endp_dm p hp hL)

end path


theorem nadj_symm {v w : ℕ × ℕ} (h : nadj v w) : nadj w v := by
  unfold nadj at *
  omega

def sh (k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.2 + k)

theorem nadj_sh (k : ℕ) (v w : ℕ × ℕ) : nadj (sh k v) (sh k w) ↔ nadj v w := by
  unfold nadj sh
  dsimp only
  constructor <;> intro h <;> omega

theorem sh_inj {k : ℕ} {v w : ℕ × ℕ} (h : sh k v = sh k w) : v = w := by
  unfold sh at h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

def gl (l : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := l.getD i (0, 0)

def IPl (l : List (ℕ × ℕ)) : Prop :=
  (∀ i, i < l.length → ∀ j, j < l.length → gl l i = gl l j → i = j) ∧
    (∀ i, i < l.length → ∀ j, j < l.length → (nadj (gl l i) (gl l j) ↔ (i + 1 = j ∨ j + 1 = i)))

instance (l : List (ℕ × ℕ)) : Decidable (IPl l) := by unfold IPl; infer_instance

theorem gl_append_lt (A B : List (ℕ × ℕ)) (i : ℕ) (h : i < A.length) :
    gl (A ++ B) i = gl A i := by
  unfold gl
  rw [List.getD_append _ _ _ _ h]

theorem gl_append_ge (A B : List (ℕ × ℕ)) (i : ℕ) (h : A.length ≤ i) :
    gl (A ++ B) i = gl B (i - A.length) := by
  unfold gl
  rw [List.getD_append_right _ _ _ _ h]

theorem gl_mem (l : List (ℕ × ℕ)) (i : ℕ) (h : i < l.length) : gl l i ∈ l := by
  unfold gl
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem gl_map (l : List (ℕ × ℕ)) (k i : ℕ) (h : i < l.length) :
    gl (l.map (sh k)) i = sh k (gl l i) := by
  unfold gl
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem ipl_append (A B : List (ℕ × ℕ)) (hA : IPl A) (hB : IPl B)
    (hx : ∀ i, i < A.length → ∀ j, j < B.length →
      gl A i ≠ gl B j ∧ (nadj (gl A i) (gl B j) ↔ (i + 1 = A.length ∧ j = 0))) :
    IPl (A ++ B) := by
  unfold IPl
  rw [List.length_append]
  constructor
  · intro i hi j hj hij
    by_cases h1 : i < A.length <;> by_cases h2 : j < A.length
    · rw [gl_append_lt A B i h1, gl_append_lt A B j h2] at hij
      exact hA.1 i h1 j h2 hij
    · rw [gl_append_lt A B i h1, gl_append_ge A B j (by omega)] at hij
      exact absurd hij (hx i h1 (j - A.length) (by omega)).1
    · rw [gl_append_ge A B i (by omega), gl_append_lt A B j h2] at hij
      exact absurd hij.symm (hx j h2 (i - A.length) (by omega)).1
    · rw [gl_append_ge A B i (by omega), gl_append_ge A B j (by omega)] at hij
      have := hB.1 (i - A.length) (by omega) (j - A.length) (by omega) hij
      omega
  · intro i hi j hj
    by_cases h1 : i < A.length <;> by_cases h2 : j < A.length
    · rw [gl_append_lt A B i h1, gl_append_lt A B j h2]
      exact hA.2 i h1 j h2
    · rw [gl_append_lt A B i h1, gl_append_ge A B j (by omega),
        (hx i h1 (j - A.length) (by omega)).2]
      constructor <;> intro h <;> omega
    · rw [gl_append_ge A B i (by omega), gl_append_lt A B j h2]
      have key := (hx j h2 (i - A.length) (by omega)).2
      constructor
      · intro h
        have := key.mp (nadj_symm h)
        omega
      · intro h
        exact nadj_symm (key.mpr (by omega))
    · rw [gl_append_ge A B i (by omega), gl_append_ge A B j (by omega),
        hB.2 (i - A.length) (by omega) (j - A.length) (by omega)]
      constructor <;> intro h <;> omega

theorem ipl_map (l : List (ℕ × ℕ)) (k : ℕ) (hl : IPl l) : IPl (l.map (sh k)) := by
  unfold IPl
  rw [List.length_map]
  refine ⟨fun i hi j hj h => ?_, fun i hi j hj => ?_⟩
  · rw [gl_map l k i hi, gl_map l k j hj] at h
    exact hl.1 i hi j hj (sh_inj h)
  · rw [gl_map l k i hi, gl_map l k j hj, nadj_sh]
    exact hl.2 i hi j hj

structure Body (l : List (ℕ × ℕ)) (w : ℕ) : Prop where
  ip : IPl l
  bd : ∀ x ∈ l, x.1 < 4 ∧ x.2 < w
  pos : 0 < l.length
  st : gl l 0 = (0, 0)
  la : gl l (l.length - 1) = (2, 0)
  col : ∀ x ∈ l, x.2 = 0 → x.1 ≠ 1

theorem cross_left (T l : List (ℕ × ℕ)) (k w : ℕ) (hl : Body l w)
    (hTk : ∀ x ∈ T, x.2 < k) (hT0 : 0 < T.length) (hTl : gl T (T.length - 1) = (0, k - 1))
    (hTc : ∀ i, i < T.length → (gl T i).2 + 1 = k → (gl T i).1 = 1 ∨ i + 1 = T.length) :
    ∀ i, i < T.length → ∀ j, j < (l.map (sh k)).length →
      gl T i ≠ gl (l.map (sh k)) j ∧
        (nadj (gl T i) (gl (l.map (sh k)) j) ↔ (i + 1 = T.length ∧ j = 0)) := by
  intro i hi j hj
  rw [List.length_map] at hj
  rw [gl_map l k j hj]
  have hTi := hTk _ (gl_mem T i hi)
  have hlj := hl.col _ (gl_mem l j hj)
  have hc := hTc i hi
  have hk : 1 ≤ k := by omega
  have hl1 : (gl T (T.length - 1)).1 = 0 := by rw [hTl]
  have hl2 : (gl T (T.length - 1)).2 = k - 1 := by rw [hTl]
  have hs1 : (gl l 0).1 = 0 := by rw [hl.st]
  have hs2 : (gl l 0).2 = 0 := by rw [hl.st]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    unfold sh at this
    dsimp only at this
    omega
  · unfold sh nadj
    dsimp only
    constructor
    · intro h
      have hy0 : (gl l j).2 = 0 := by omega
      have hx : (gl T i).2 + 1 = k := by omega
      rcases hc hx with h1 | h1
      · exfalso
        apply hlj hy0
        omega
      · refine ⟨h1, ?_⟩
        have hi' : i = T.length - 1 := by omega
        subst hi'
        have : gl l j = gl l 0 := Prod.ext (by omega) (by omega)
        exact hl.ip.1 j hj 0 hl.pos this
    · rintro ⟨h1, rfl⟩
      have hi' : i = T.length - 1 := by omega
      subst hi'
      left
      omega

theorem cross_right (l U : List (ℕ × ℕ)) (k w : ℕ) (hl : Body l w)
    (hUk : ∀ x ∈ U, x.2 < k) (hU0 : 0 < U.length) (hUf : gl U 0 = (2, k - 1))
    (hUc : ∀ j, j < U.length → (gl U j).2 + 1 = k → (gl U j).1 = 1 ∨ j = 0) :
    ∀ i, i < (l.map (sh k)).length → ∀ j, j < U.length →
      gl (l.map (sh k)) i ≠ gl U j ∧
        (nadj (gl (l.map (sh k)) i) (gl U j) ↔ (i + 1 = (l.map (sh k)).length ∧ j = 0)) := by
  intro i hi j hj
  rw [List.length_map] at hi ⊢
  rw [gl_map l k i hi]
  have hUj := hUk _ (gl_mem U j hj)
  have hli := hl.col _ (gl_mem l i hi)
  have hc := hUc j hj
  have hk : 1 ≤ k := by omega
  have hf1 : (gl U 0).1 = 2 := by rw [hUf]
  have hf2 : (gl U 0).2 = k - 1 := by rw [hUf]
  have hs1 : (gl l (l.length - 1)).1 = 2 := by rw [hl.la]
  have hs2 : (gl l (l.length - 1)).2 = 0 := by rw [hl.la]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    unfold sh at this
    dsimp only at this
    omega
  · unfold sh nadj
    dsimp only
    constructor
    · intro h
      have hy0 : (gl l i).2 = 0 := by omega
      have hx : (gl U j).2 + 1 = k := by omega
      rcases hc hx with h1 | h1
      · exfalso
        apply hli hy0
        omega
      · refine ⟨?_, h1⟩
        subst h1
        have : gl l i = gl l (l.length - 1) := Prod.ext (by omega) (by omega)
        have := hl.ip.1 i hi (l.length - 1) (by have := hl.pos; omega) this
        omega
    · rintro ⟨h1, rfl⟩
      have hi' : i = l.length - 1 := by omega
      subst hi'
      left
      omega

theorem ipl_mid (T U : List (ℕ × ℕ)) (M : List (ℕ × ℕ)) (hM : 0 < M.length)
    (hTU : ∀ i, i < T.length → ∀ j, j < U.length → gl T i ≠ gl U j ∧ ¬ nadj (gl T i) (gl U j))
    (hMU : ∀ i, i < M.length → ∀ j, j < U.length →
      gl M i ≠ gl U j ∧ (nadj (gl M i) (gl U j) ↔ (i + 1 = M.length ∧ j = 0))) :
    ∀ i, i < (T ++ M).length → ∀ j, j < U.length →
      gl (T ++ M) i ≠ gl U j ∧
        (nadj (gl (T ++ M) i) (gl U j) ↔ (i + 1 = (T ++ M).length ∧ j = 0)) := by
  intro i hi j hj
  rw [List.length_append] at hi ⊢
  by_cases h : i < T.length
  · rw [gl_append_lt T M i h]
    refine ⟨(hTU i h j hj).1, ?_⟩
    constructor
    · intro h'
      exact absurd h' (hTU i h j hj).2
    · intro h'
      omega
  · rw [gl_append_ge T M i (by omega)]
    have := hMU (i - T.length) (by omega) j hj
    refine ⟨this.1, ?_⟩
    rw [this.2]
    constructor <;> intro h <;> omega

def G6T : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (0, 3), (0, 4), (0, 5)]

def G6U : List (ℕ × ℕ) := [(2, 5), (2, 4), (3, 4), (3, 3), (3, 2), (3, 1), (3, 0), (2, 0)]

theorem g6_facts :
    IPl G6T ∧ IPl G6U ∧ (∀ x ∈ G6T, x.1 < 4 ∧ x.2 < 6) ∧ (∀ x ∈ G6U, x.1 < 4 ∧ x.2 < 6) ∧
      gl G6T (G6T.length - 1) = (0, 6 - 1) ∧ gl G6U 0 = (2, 6 - 1) ∧
      (∀ i, i < G6T.length → (gl G6T i).2 + 1 = 6 → (gl G6T i).1 = 1 ∨ i + 1 = G6T.length) ∧
      (∀ j, j < G6U.length → (gl G6U j).2 + 1 = 6 → (gl G6U j).1 = 1 ∨ j = 0) ∧
      (∀ i, i < G6T.length → ∀ j, j < G6U.length →
        gl G6T i ≠ gl G6U j ∧ ¬ nadj (gl G6T i) (gl G6U j)) ∧
      (∀ x ∈ G6T, x.2 = 0 → x.1 ≠ 1) ∧ (∀ x ∈ G6U, x.2 = 0 → x.1 ≠ 1) ∧
      gl G6T 0 = (0, 0) ∧ gl G6U (G6U.length - 1) = (2, 0) := by
  decide +kernel

theorem ext6 (l : List (ℕ × ℕ)) (w : ℕ) (hl : Body l w) :
    Body (G6T ++ l.map (sh 6) ++ G6U) (w + 6) ∧
      (G6T ++ l.map (sh 6) ++ G6U).length = l.length + 16 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := g6_facts
  have hT0 : 0 < G6T.length := by decide
  have hU0 : 0 < G6U.length := by decide
  have hTk : ∀ x ∈ G6T, x.2 < 6 := fun x hx => (f3 x hx).2
  have hUk : ∀ x ∈ G6U, x.2 < 6 := fun x hx => (f4 x hx).2
  have hM : 0 < (l.map (sh 6)).length := by rw [List.length_map]; exact hl.pos
  have hTM := ipl_append G6T (l.map (sh 6)) f1 (ipl_map l 6 hl.ip)
    (cross_left G6T l 6 w hl hTk hT0 f5 f7)
  have hall := ipl_append (G6T ++ l.map (sh 6)) G6U hTM f2
    (ipl_mid G6T G6U (l.map (sh 6)) hM f9 (cross_right l G6U 6 w hl hUk hU0 f6 f8))
  have hlen : (G6T ++ l.map (sh 6) ++ G6U).length = l.length + 16 := by
    simp only [List.length_append, List.length_map]
    have : G6T.length = 8 := rfl
    have : G6U.length = 8 := rfl
    omega
  refine ⟨⟨hall, ?_, by omega, ?_, ?_, ?_⟩, hlen⟩
  · intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨y, hy, rfl⟩) | hx
    · have := f3 x hx; omega
    · have := hl.bd y hy; unfold sh; dsimp only; omega
    · have := f4 x hx; omega
  · have hp0 : 0 < (G6T ++ l.map (sh 6)).length := by rw [List.length_append]; omega
    rw [gl_append_lt (G6T ++ l.map (sh 6)) G6U 0 hp0, gl_append_lt G6T (l.map (sh 6)) 0 hT0, f12]
  · have hle : (G6T ++ l.map (sh 6)).length ≤ l.length + 16 - 1 := by
      simp only [List.length_append, List.length_map]
      have : G6T.length = 8 := rfl
      omega
    rw [hlen, gl_append_ge (G6T ++ l.map (sh 6)) G6U (l.length + 16 - 1) hle]
    have h8 : l.length + 16 - 1 - (G6T ++ List.map (sh 6) l).length = G6U.length - 1 := by
      simp only [List.length_append, List.length_map]
      have : G6T.length = 8 := rfl
      have : G6U.length = 8 := rfl
      omega
    rw [h8, f13]
  · intro x hx h0
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨y, hy, rfl⟩) | hx
    · exact f10 x hx h0
    · unfold sh at h0; dsimp only at h0; omega
    · exact f11 x hx h0

def A3 : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (3, 1), (3, 0), (2, 0)]

def A6 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (2, 4),
    (3, 4), (3, 3), (3, 2), (3, 1), (3, 0), (2, 0)]

theorem body_A3 : Body A3 3 := by
  have h : IPl A3 ∧ (∀ x ∈ A3, x.1 < 4 ∧ x.2 < 3) ∧ 0 < A3.length ∧ gl A3 0 = (0, 0) ∧
      gl A3 (A3.length - 1) = (2, 0) ∧ (∀ x ∈ A3, x.2 = 0 → x.1 ≠ 1) := by
    decide +kernel
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem body_A6 : Body A6 6 := by
  have h : IPl A6 ∧ (∀ x ∈ A6, x.1 < 4 ∧ x.2 < 6) ∧ 0 < A6.length ∧ gl A6 0 = (0, 0) ∧
      gl A6 (A6.length - 1) = (2, 0) ∧ (∀ x ∈ A6, x.2 = 0 → x.1 ≠ 1) := by
    decide +kernel
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem body_family2 (m : ℕ) : (∃ l, Body l (3 + 3 * m) ∧ l.length = 8 * m + 9) ∧
    (∃ l, Body l (3 + 3 * (m + 1)) ∧ l.length = 8 * (m + 1) + 9) := by
  induction m with
  | zero => exact ⟨⟨A3, body_A3, rfl⟩, ⟨A6, body_A6, rfl⟩⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨l, hl, hlen⟩ := ih.1
    obtain ⟨h1, h2⟩ := ext6 l (3 + 3 * m) hl
    refine ⟨G6T ++ l.map (sh 6) ++ G6U, ?_, ?_⟩
    · have e : 3 + 3 * m + 6 = 3 + 3 * (m + 1 + 1) := by ring
      rw [← e]
      exact h1
    · rw [h2, hlen]
      ring

theorem body_family (m : ℕ) : ∃ l, Body l (3 + 3 * m) ∧ l.length = 8 * m + 9 :=
  (body_family2 m).1

def C2T : List (ℕ × ℕ) := [(3, 0), (2, 0), (1, 0), (1, 1), (0, 1)]

def C4U : List (ℕ × ℕ) :=
  [(2, 3), (1, 3), (1, 2), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2)]

theorem c2_facts :
    IPl C2T ∧ (∀ x ∈ C2T, x.1 < 4 ∧ x.2 < 2) ∧ gl C2T (C2T.length - 1) = (0, 2 - 1) ∧
      (∀ i, i < C2T.length → (gl C2T i).2 + 1 = 2 → (gl C2T i).1 = 1 ∨ i + 1 = C2T.length) := by
  decide +kernel

theorem c4_facts :
    IPl C4U ∧ (∀ x ∈ C4U, x.1 < 4 ∧ x.2 < 4) ∧ gl C4U 0 = (2, 4 - 1) ∧
      (∀ j, j < C4U.length → (gl C4U j).2 + 1 = 4 → (gl C4U j).1 = 1 ∨ j = 0) := by
  decide +kernel

def B1 : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0), (3, 0)]

def B2 : List (ℕ × ℕ) := [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (3, 0)]

def B4 : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (2, 2), (2, 3), (1, 3), (0, 3), (0, 2)]

theorem base_facts :
    (IPl B1 ∧ ∀ x ∈ B1, x.1 < 4 ∧ x.2 < 1) ∧ (IPl B2 ∧ ∀ x ∈ B2, x.1 < 4 ∧ x.2 < 2) ∧
      (IPl B4 ∧ ∀ x ∈ B4, x.1 < 4 ∧ x.2 < 4) := by
  decide +kernel

theorem lower (n : ℕ) (hn : 1 ≤ n) :
    ∃ l : List (ℕ × ℕ), IPl l ∧ (∀ x ∈ l, x.1 < 4 ∧ x.2 < n) ∧ l.length = conjecturedT4 n := by
  obtain ⟨b1, b2, b4⟩ := base_facts
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 3 * m := ⟨n / 3 - 1, by omega⟩
    obtain ⟨l, hl, hlen⟩ := body_family m
    refine ⟨l, hl.ip, hl.bd, ?_⟩
    rw [hlen]
    unfold conjecturedT4
    split_ifs <;> omega
  · by_cases h1 : n = 1
    · subst h1
      exact ⟨B1, b1.1, b1.2, rfl⟩
    by_cases h4 : n = 4
    · subst h4
      exact ⟨B4, b4.1, b4.2, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 3 * m := ⟨(n - 7) / 3, by omega⟩
    obtain ⟨l, hl, hlen⟩ := body_family m
    obtain ⟨c1, c2, c3, c4⟩ := c4_facts
    have hUk : ∀ x ∈ C4U, x.2 < 4 := fun x hx => (c2 x hx).2
    have hU0 : 0 < C4U.length := by decide
    refine ⟨l.map (sh 4) ++ C4U, ipl_append _ _ (ipl_map l 4 hl.ip) c1
      (cross_right l C4U 4 _ hl hUk hU0 c3 c4), ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · have := hl.bd y hy; unfold sh; dsimp only; omega
      · have := c2 x hx; omega
    · simp only [List.length_append, List.length_map, hlen]
      have : C4U.length = 11 := rfl
      rw [this]
      unfold conjecturedT4
      split_ifs <;> omega
  · by_cases h2 : n = 2
    · subst h2
      exact ⟨B2, b2.1, b2.2, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 3 * m := ⟨(n - 5) / 3, by omega⟩
    obtain ⟨l, hl, hlen⟩ := body_family m
    obtain ⟨c1, c2, c3, c4⟩ := c2_facts
    have hTk : ∀ x ∈ C2T, x.2 < 2 := fun x hx => (c2 x hx).2
    have hT0 : 0 < C2T.length := by decide
    refine ⟨C2T ++ l.map (sh 2), ipl_append _ _ c1 (ipl_map l 2 hl.ip)
      (cross_left C2T l 2 _ hl hTk hT0 c3 c4), ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with hx | ⟨y, hy, rfl⟩
      · have := c2 x hx; omega
      · have := hl.bd y hy; unfold sh; dsimp only; omega
    · simp only [List.length_append, List.length_map, hlen]
      have : C2T.length = 5 := rfl
      rw [this]
      unfold conjecturedT4
      split_ifs <;> omega

theorem toFin (l : List (ℕ × ℕ)) (n : ℕ) (hl : IPl l) (hb : ∀ x ∈ l, x.1 < 4 ∧ x.2 < n) :
    ∃ p : Fin l.length → Fin 4 × Fin n, IsInducedPath p := by
  refine ⟨fun i => (⟨(gl l i).1, (hb _ (gl_mem l i i.2)).1⟩,
    ⟨(gl l i).2, (hb _ (gl_mem l i i.2)).2⟩), ?_, ?_⟩
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Fin.ext (hl.1 i i.2 j j.2 (Prod.ext h.1 h.2))
  · intro i j
    rw [← hl.2 i i.2 j j.2]
    unfold gridAdj nadj
    simp only [Fin.mk.injEq]

end A360917P

theorem OMA.solution : type_of% @OMA.S_oeis_a360917.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · obtain ⟨l, hl, hb, hlen⟩ := A360917P.lower n hn
    obtain ⟨p, hp⟩ := A360917P.toFin l n hl hb
    show ∃ p : Fin (OMA.S_oeis_a360917.conjecturedT4 n) → Fin 4 × Fin n,
      OMA.S_oeis_a360917.IsInducedPath p
    rw [← hlen]
    exact ⟨p, hp⟩
  · rintro L ⟨p, hp⟩
    exact A360917P.upper p hn hp
