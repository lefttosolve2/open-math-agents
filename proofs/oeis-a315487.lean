import OMAStatements.S_oeis_a315487

namespace OMA.S_oeis_a315487






abbrev V := ℤ × ℤ × Fin 42

def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 631047603165383250
  | 1 => 636896113813990800
  | 2 => 635733895664775600
  | 3 => 671761557705078225
  | 4 => 491694785552522475
  | 5 => 449818612863612300
  | 6 => 631083922482546225
  | 7 => 636932433131153775
  | 8 => 599741452356267375
  | 9 => 598579234207052175
  | 10 => 598542914889889200
  | 11 => 634570576930191825
  | 12 => 454468586045841675
  | 13 => 491658466235359500
  | 14 => 528849447010245900
  | 15 => 486973274321335725
  | 16 => 487009593638498700
  | 17 => 450981931598196075
  | 18 => 595056260442243600
  | 19 => 562551572166749550
  | 20 => 597380696740674000
  | 21 => 490496248086144300
  | 22 => 523000936361638350
  | 23 => 488171811787713900
  | 24 => 632246140631761425
  | 25 => 452144149747411275
  | 26 => 600904771090851150
  | 27 => 563713790315964750
  | 28 => 561389354017534350
  | 29 => 561353034700371375
  | 30 => 633408358780976625
  | 31 => 453306367896626475
  | 32 => 527686128275662125
  | 33 => 564877109050548525
  | 34 => 524163154510853550
  | 35 => 524199473828016525
  | 36 => 596218478591458800
  | 37 => 559028598401940975
  | 38 => 526523910126446925
  | 39 => 525361691977231725
  | 40 => 560190816551156175
  | 41 => 489334029936929100
  | _ => 0

def Ac (i : Fin 12) : ℤ := tget 377799608100170025 5 16 i.val

def Bc (i : Fin 12) : ℤ := tget 638094651280368975 5 16 i.val

def Cc (s : Fin 42) (i : Fin 12) : ℤ := tget (CcT s.val) 5 16 i.val

def AcN (i : ℕ) : ℕ := tgetN 377799608100170025 5 i

def BcN (i : ℕ) : ℕ := tgetN 638094651280368975 5 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem Ac_eq (i : Fin 12) : Ac i = (AcN i.val : ℤ) - 16 := rfl

theorem Bc_eq (i : Fin 12) : Bc i = (BcN i.val : ℤ) - 16 := rfl

theorem Cc_eq (s : Fin 42) (i : Fin 12) : Cc s i = (CcN s.val i.val : ℤ) - 16 := rfl


def pot (v : V) (i : Fin 12) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 12) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩

theorem cls (P : Fin 42 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40) (h41 : P 41) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41]

def dl (e : Fin 42 × Fin 42 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 42 × Fin 42 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem shift (x y : ℤ) (e : Fin 42 × Fin 42 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

theorem farkas (x y : ℤ) (s : Fin 42) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

def fdN (i j f : ℕ) : ℕ := tgetN 6028883651645053738517648172978691069715793206909836902875368686454605780001552265210431700938849253626937658211049587340936677709814074981975356919449912542389803862578353543939513837971305526309888186660858657420415531683304990993874282262714977855186050716955522535391974678222738958296190264147918746030427107213608732739334396460273230554533370411423208562894432857636606533604039545716707193699825384972021602612549623949905642656509028277116618708660886580063966379932670826338493145556429464148261403173914685319223348054609501466195163966794757129421832305525675916628477749639229759494007865963742279940923228479188431858782411614498865274043954146810236782094457065641488291834206523674930135107802657926694350605635432696549203399982040493708665752654585075209087317780198253058111329889780758529959139341745034486874266937774112241489203541484471664804094737481644151375777351364392650304997317692983137593755181354778158776630704679033665960342498456533321070229273776598288559763295206583818470984019762581095085471281091860801350675388305477639229018950383306080899949649313194758328692333644059795223391904423474976073717561856598009260748640517893001490520327424014040358490814799187849304432856492911259029753116513403722873453722115220028403264324316374968171666418303858797791719696047617147208872768650414516006056508691568568691552858846995569731087432867956150469588313771658996597616312589714495063601513413980091603719757685277731202100365040435131195364243889476605697877001480633434509528511763501191317195584842872691380528001411859871091955093513908925839775476059135565180967973194436944704917783684688930162741762946132381130836843744086030571119310531653471990515666490902352760325480605732098814184489512954654021884430138284317242676043749923999407716727521280 7 ((i * 12 + j) * 6 + f)

def fd (i j : Fin 12) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 1 % 12, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 12) : ℤ := fd i j 2

def fm2 (i j : Fin 12) : ℤ := fd i j 3

def fm0 (i j : Fin 12) : ℤ := fd i j 4

def fmj (i j : Fin 12) : ℤ := fd i j 5

def srcv (p : ℕ) : ℕ := tgetN 887805206878750559045525744212280470968984997825262316802801270662005745030139570338405004230420252603602946556057333082150243963841522384387517816658693575022872396111193325251470537909169383699955395207158222163080964757955659287495369574148183430457390907371153161174245149456182361185184393853609847598616873596245067462018231177653907122632349441376215172522496199813717595523423141888 6 p

def dstv (p : ℕ) : ℕ := tgetN 844121791199246603887269851600884536483156475779862525876749189480983527073851119783642153805701557685107516937839117099282151587600312234911842228279632494496808201081881808776271516962363721283879257608596294552466577309245138514966507516957202690279385378299137876870921653793978451192421024729652925596087057928767811321341803415037597369158936080497651121589618576699865351603563553089 6 p

def dxv (p : ℕ) : ℕ := tgetN 3696892925494419812771218912190778404617402209739228502648068308650896744055319661469778056849460293596810444704234807635203151121 2 p

def dyv (p : ℕ) : ℕ := tgetN 3696892925494419043200785389429791344867163911575130577238790603115716992673435705194638659165705200827555225058149858432219698772 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 7146739899547299188781226068962892246872384562644281744945143492907519838567520785432304865350395301546862361743099367465387323620734788504449192111556234251285011922571686021659255396083441270057827907625433425640590783413907462983216614090147583135987720739030926377255575676238118315634816660125603820298387791053187215154256167736109875259969108890654830329481891664154215311226509020797626359128916487471108661258118406157379290495399668472858599917169533883908293555003816035108348539412592437470461711771257265728612166658578080920934328750264718062593497800917757136532297993128894487695341630089108574519886509443014289507171549516410217805984793774631502130276294720233512631585800369945473614906598477113229346984976480802654197374312495169848933938908192330941378902922780365147220585471002789359342804034156078822843030264470610594954957056325935629923352344441513782056780429242730607148408384863560013796891841545256544188028723088664957684443549075515649336451714886449149518551641138677934339847722900657796672937914261732977285851064471091472466758614118589594083256674857799071815847782057858145673558627117240670410546835134598819483837476425678521483678665820309169149008839563747842438187496818531600907877237065650811598122166391656357879678803239143680994764635665056196524524366250741690542614539550719144689937793855107176306609124800195058539075907776842027002196726753891745334953751812203549207175067153491037568609469779862366111948162510044541839316244339931689121163286777349506470394614410871500976157031195484119072283169345767241258208351739177403337058760207155166205266636302091531414277596776384933381898631510337410686314790915226945866660554448593435677323044805832487585115879771580429895215722633374768997845874633882739672929486898618294338196338221523794289891512707520369042600710837906874358088145071517744551157215037356636669277276507651663294055787468586928011735396643063555501678350119349339929172097547033038640688699575176178123839259130504035847740257323416152362425345975550649972012248718859313739382098511133375626640571951607333098247938131323043647888060873254103335850919149044595842769479168965353424778084738494912535125706562872863445756114818656173756468877938159364728697147883347515639508035677775929950658239111598373230596725304855034856440204736482034353401400503518465115240734164975846252820617987900265385398832903261959814061527779356168004590905470662849514309562452556615689924037701112539650313518926919267687197659413345053515641452033163365026981745758597368877193944818081075105853866497007033955841851004152805288570080464558401395818699831453690655986364194455723170244872625154615138835764632297807800819738322119594342101472410179806608191188147916319209712245873198162858131055446292436548624551857449346855230885123095403738348414944853463630340563555020903379591795660323856274570646899307627194647930423052392013113207643952368597488767906817665245328185533360314924526040835633532578741824379209536868618553691439424522845298848278784904323890803558844316326281199193774771344093995215202587798864215279951050636730244907672782084231 4 (p * 12 + j)

def dlv (p : ℕ) (j : Fin 12) : ℤ := (dlvN p j.val : ℤ) - 8

theorem dlv_neg (p : ℕ) (j : Fin 12) (h : dlvN p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem dlv_le (p : ℕ) (j : Fin 12) (c : ℕ) (h : dlvN p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

def nxt (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 12) : Fin 12 := ⟨(i.val + 11) % 12, Nat.mod_lt _ (by norm_num)⟩

def nonadj (i j : Fin 12) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 12) + fdN i j 3 * AcN (fdN i j 1 % 12) + fdN i j 5 * AcN i + fdN i j 4 * 16 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 12) + fdN i j 3 * BcN (fdN i j 1 % 12) + fdN i j 5 * BcN i + fdN i j 4 * 16 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 12) + fdN i j 3 * CcN s (fdN i j 1 % 12) + fdN i j 5 * CcN s i +
      fdN i j 4 * 32)

def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

def farOK : Bool := (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 42).all fun s => (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farCN s i j

def dlOK : Bool :=
  (List.range 216).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 12).all fun j =>
      dlvN p j + 1 * AcN j + 16 * dxv p + 1 * BcN j + 16 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 32 + CcN (dstv p) j + 8

def farCert (s : Fin 42) (i j : Fin 12) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (16 - Cc s i)

theorem far (s : Fin 42) (i j : Fin 12) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 15 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 16 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc') (bound_of hF h)

def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega


def cr0 (i : Fin 12) : ℤ :=
  (Ac i - Ac (nxt i)) * (Bc i - Bc (prv i)) - (Ac i - Ac (prv i)) * (Bc i - Bc (nxt i))
def crSgn (i : Fin 12) : ℤ := if 0 < cr0 i then 1 else -1
def crU0 (i : Fin 12) : ℤ := crSgn i * cr0 i
def crU1 (i : Fin 12) : ℤ := crSgn i * (Ac i * (Bc i - Bc (prv i)) - Bc i * (Ac i - Ac (prv i)))
def crU2 (i : Fin 12) : ℤ := crSgn i * ((Ac i - Ac (nxt i)) * Bc i - (Bc i - Bc (nxt i)) * Ac i)
def gdN (i : Fin 12) : ℤ := Int.gcd (Ac i - Ac (nxt i)) (Bc i - Bc (nxt i))
def gdP (i : Fin 12) : ℤ := Int.gcd (Ac i - Ac (prv i)) (Bc i - Bc (prv i))

def ok0 (s : Fin 42) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  (List.range 216).any fun p =>
    Nat.beq (srcv p) s.val && Nat.ble (Nat.add (dlvN p i.val) 1) 8 &&
      Nat.ble (Nat.add (dlvN p (nxt i).val) 1) (Nat.add c1.val 8) &&
      Nat.ble (Nat.add (dlvN p (prv i).val) 1) (Nat.add c2.val 8)

def ruleOK (s : Fin 42) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  ok0 s i c1 c2 ||
  decide (c1.val ≤ 1 ∧ ¬ gdN i ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i))) ||
  decide (c2.val ≤ 1 ∧ ¬ gdP i ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i))) ||
  decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < crU0 i ∧
    crU1 i * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
      crU2 i * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + crU0 i * Cc s i ≤ crU0 i * 15)

theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h : ∀ q : ℕ, q < 7 → ∀ s : Fin 42, s.val / 6 = q → ∀ i c1 c2, ruleOK s i c1 c2 = true := by
    intro q hq
    interval_cases q <;> decide +kernel
  exact fun s => h _ (by have := s.isLt; omega) s rfl

theorem far_cert (s : Fin 42) (i j : Fin 12) (hij : nonadj i j) : farCert s i j := by
  have hn : nearB i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 12 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 11) % 12 := fun h => h3 (Fin.ext h)
    simp only [nearB, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := tables_ok.1
  have hc := tables_ok.2.1
  unfold farOK at hxy
  unfold farCOK at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [farXYN, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [farCN, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [farCert, fm1, fm2, fmj, fm0, fd, Ac_eq, Bc_eq, Cc_eq, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem edge_at (p : ℕ) (hp : p < 216) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (dxv p : ℤ) - 1 := by omega
  have ey : dy = (dyv p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, Ac_eq, Bc_eq, Cc_eq, h1, h2]
  linear_combination hN

theorem edge_tab (p : ℕ) (hp : p < 216) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 42) (i : Fin 12) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 15)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 15 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

theorem far_step (s : Fin 42) (i : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 15 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := le_F (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := le_F (x, y, s) (prv i); omega
  have hv := tables_ok.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
    (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := scl_le _ p1
  have q2 := scl_le _ p2
  unfold ruleOK at hv
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with ((hv0 | ⟨hc1, hg1⟩) | ⟨hc2, hg2⟩) | ⟨hc1, hc2, hu0, hc⟩
  · obtain ⟨p_idx, hp_mem, hp_ok⟩ := List.any_eq_true.1 hv0
    have hlen : p_idx < 216 := List.mem_range.1 hp_mem
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hp_ok
    obtain ⟨hsrc, hdiN, hdnN, hdpN⟩ := hp_ok
    have hdi := dlv_neg _ _ hdiN
    have hdn := dlv_le _ _ _ hdnN
    have hdp := dlv_le _ _ _ hdpN
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hl : p_idx < E.length := (show E.length = 216 by decide +kernel) ▸ hlen
    have hmem : E.getD p_idx (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    rw [hdl] at hdi hdn hdp
    rw [hs0] at hsrc
    generalize E.getD p_idx (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := adj_of_mem e hmem x y
    rw [hs] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hji : j = i
    · subst hji; omega
    by_cases hjn : j = nxt i
    · subst hjn; omega
    by_cases hjp : j = prv i
    · subst hjp; omega
    have hna : nonadj i j := ⟨hji, hjn, hjp⟩
    have := far s i j (far_cert s i j hna) x y h hF
    omega
  · have e1 := scl_eq _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 hg1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ (gdN i) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hg1 (by linear_combination e1)).elim
  · have e2 := scl_eq _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 hg2
    simp only [pot] at e2
    exact (dvd_contra x y _ _ _ (gdP i) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hg2 (by linear_combination e2)).elim
  · exact (point_contra x y s i _ _ (crU1 i) (crU2 i) (crU0 i) hu0
      (by unfold crU1 crU2 crU0 cr0; ring) (by unfold crU1 crU2 crU0 cr0; ring)
      hc (scl_eq _ p1 hc1) (scl_eq _ p2 hc2) (h ▸ hF)).elim

theorem far_desc (v : V) (hF : 15 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

theorem farkas_ub (x y : ℤ) (s : Fin 42) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

theorem box_c0 : ∀ s : Fin 42, 0 < 1 * (Cc s 4 - 15) + 6 * (Cc s 11 - 15) + 0 * (Cc s 0 - 15) + 35 * 4 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 42, 0 < 6 * (Cc s 5 - 15) + 1 * (Cc s 10 - 15) + 0 * (Cc s 0 - 15) + 35 * 4 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 42, 0 < 6 * (Cc s 4 - 15) + 1 * (Cc s 11 - 15) + 0 * (Cc s 0 - 15) + 35 * 4 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 42, 0 < 6 * (Cc s 9 - 15) + 1 * (Cc s 11 - 15) + 0 * (Cc s 0 - 15) + 43 * 4 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 42, 0 < 6 * (Cc s 5 - (-1)) + 6 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

theorem near_box (x y : ℤ) (s : Fin 42) (hF : F (x, y, s) ≤ 15) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 4 11 0 15 1 6 0 1 0 4 35 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 10 0 15 6 1 0 (-1) 0 4 35 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 11 0 15 6 1 0 0 1 4 35 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 11 0 15 6 1 0 0 (-1) 4 43 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 6 6 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

def hint (a b s : ℕ) : ℕ := 84530792649395498509618724881109131962227880887217527458019327313143459588916075633394662370970562660021084374182740047822285201376693792067275851090219136305464201736132460129890446340492995741534335342001076690321616369512515677413196885723287795605577891680843578389863294898347918527943689128546996276186931826795645509336740033822684029248988516838168196118829055158523380699416422310441731172716735301335160999804180841946971398447575447785237537553396151574580694858394718799593433837594520692416067864997262888399939601753203482417761531639235388029032434897065669774278144956046492716882850321389354582429402446697558768416290334768118704549842998730136039240101117462711447228671599425992229890267794318676621335341342527930592896050051807030700667963297912867333666476698653491559579507738959361448778103952922403593553868013229838325130380679411128073388521075224635086344041079790022169395993220848197720211852933194165668137071514057431792090199359927191336549698305557311753227836245388346199634150933740950418486396751023524434227979992647352056995951834398049736541858164957714992328378491320634566547417926025262730840780541339021953422149433196659719254350085289696110721685103190606732253137734867414419328591716379424340799819480244244373798471967238661929565261051514066720994382899007514474383053362840271764620290823360235784248774863210844141248473567474291458772685038297084417040522248925700903497016548919291967598045703996390517808910392770466512213649282078310736102172480452816291256605809809105694277233316537312731973803370200550732368901280781023310005858622969153021361135983571851531432667497042745761025465304865132588244193999925667276692315644965142835361437580012878631310846772714535066300239494149377053421666256058119941322572552620925236740685370033576966864002551967650164033645562967152734800999253249962214307973423963802690732007165978401585532964909966047070976987194268072463019497240195388662365642874592675650915520843627200724855749663627637922378782610427440628694197549976094522376503321945861816088750812646687706173949990539932155053974156208266980934011074383371327928187590014287507517974318359353718254920181843268542049867155736579629724170532104758201217328665300933223090555046382194432784896423622681446227871540883736407056629062216806177650744522203968408361666435752537916349295707646204213334660112455553533985885689768946684776551996641147827955484765553411075097371372148671745434148760045600600841375292583253044123014306668764566295035937871004881431490862238346579613987641743233985868440814638487800312563374139933290228416787126161654518411494053719826144185591323587315145787006558448928818721243419229195731976596467934605040766897000639492381851976894402703042063419061481540346640497632279138628790161881633637975634655318131507036695417288078873031366858224621089876940301370430031441935484011222106926200114374236407938802861543917204845520438941955589219112086151547008274734468379071770912547309013890579245333391312592875869558709900361318146773007787485637415530044269804845307362987578453538637044339611379473485182433174683444636845705222304223097202089754750027847494162894262547059553069289164223613552851262143619090783961139525544346912009364580181679940809684069230092994853627073416065718646713184064415297206154410102801121192617032651510307153459017191831335607150932824256672779816524759473002162280043754138001266596857631991103769327304859339594826627051833705195751379861937738089871655673714450259923099155653160738660282786765207210708795619629380538802579812323836038401895431550560849736124809668577943159413519827611010475950786634120444459986315738451107225202714988318724629610268413021327173743254848718749525072357469961685824584313231452412051180297758293331645838864999228545327284848533265443206348689127928721878514827980432373296995878302936885710976545015626759134544986238586362003456404161377827431720822026935065378816 >>> (8 * ((a * 7 + b) * 42 + s)) % 2 ^ 8

def fnt (a b s : ℕ) (i : Fin 12) : ℕ :=
  tgetN 24798853357824 4 i.val * a + tgetN 156056971968534 4 i.val * b + tgetN 449458290256481739589284098921870071581435575121312758823004638384911200632083194610579669089824704803956405184686401037675615640084325508538351007397045435715463197664101080675081931908946853842542460675608794672953506663595418102122462062604907344594798573734455634389266161633627287885622213560916734378365395570158653372118243387130386985521797376308241001396494295596069196422953586996690978900185011825276504787705778360497960722448131574156446151686490797452590478329826505413343518172491668589832315649265037462787312447841604032979265683608048609251780870862715860416252626095620687962398484828192921737337745623465922108234181437041233618756432960350428337385090896778001077195503940121978266069120934977196355941651686951304897180536632790992823040408975251920465437446055404310159517269520193290320936419560602827406584891643572688532181402692793638829701991009714818180117862039151102281586385810816592831580284317988737522575696236530807772633012682176636362645945114747918052028567725284839411801329108606856359016223615963774447981905147199793475 7 (s * 12 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)) (fnt a b s 10)) (fnt a b s 11)

theorem fnt_tab : ∀ s : Fin 42, ∀ i : Fin 12, (tgetN 24798853357824 4 i.val : ℤ) = Ac i + 7 ∧
    (tgetN 156056971968534 4 i.val : ℤ) = Bc i + 7 ∧
    (tgetN 449458290256481739589284098921870071581435575121312758823004638384911200632083194610579669089824704803956405184686401037675615640084325508538351007397045435715463197664101080675081931908946853842542460675608794672953506663595418102122462062604907344594798573734455634389266161633627287885622213560916734378365395570158653372118243387130386985521797376308241001396494295596069196422953586996690978900185011825276504787705778360497960722448131574156446151686490797452590478329826505413343518172491668589832315649265037462787312447841604032979265683608048609251780870862715860416252626095620687962398484828192921737337745623465922108234181437041233618756432960350428337385090896778001077195503940121978266069120934977196355941651686951304897180536632790992823040408975251920465437446055404310159517269520193290320936419560602827406584891643572688532181402692793638829701991009714818180117862039151102281586385810816592831580284317988737522575696236530807772633012682176636362645945114747918052028567725284839411801329108606856359016223615963774447981905147199793475 7 (s.val * 12 + i.val) : ℤ) = Cc s i - Ac i * 3 - Bc i * 3 + 41 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 42) (i : Fin 12) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 3, (b : ℤ) - 3, s) i + (41 + 7 * a + 7 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 42) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 3, (b : ℤ) - 3, s) + (41 + 7 * a + 7 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

def nearOK : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 42).all fun s =>
    Nat.blt (56 + 7 * a + 7 * b) (FN a b s) || (a == 3 && b == 3 && s == 18) ||
      (Nat.blt (hint a b s) 216 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 14 ==
          FN a b s + 7 * dxv (hint a b s) + 7 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 15) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 3).toNat (by omega) (y + 3).toNat (by omega) s.val s.isLt
  have ex : (((x + 3).toNat : ℕ) : ℤ) - 3 = x := by omega
  have ey : (((y + 3).toNat : ℕ) : ℤ) - 3 = y := by omega
  generalize (x + 3).toNat = a at h' ex
  generalize (y + 3).toNat = b at h' ey
  have fv := FN_eq a b s
  rw [ex, ey] at fv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h'
  rcases h' with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨hlen, hs⟩, hdx⟩, hdy⟩, hfe⟩
  · have c1 := (Nat.cast_lt (α := ℤ)).mpr h1
    push_cast at c1
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 18 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := edge_tab _ hlen
    have he : E.getD (hint a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [← e2] at hfe
    generalize E.getD (hint a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := adj_of_mem _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := FN_eq (a + dxv (hint a b s.val) - 1) (b + dyv (hint a b s.val) - 1) s2
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 3 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 3 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 15
  · exact near_desc v hF hv
  · exact far_desc v (by omega)

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

theorem dist_eq (v : V) : G.dist v0 v = (F v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0
    decide
  · intro u w h
    have := lip u w h
    have := F_nonneg w
    have := F_nonneg u
    show (F w).toNat ≤ (F u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := F_nonneg w
    show (F w).toNat + 1 = (F v).toNat
    omega


namespace Count

def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

def AW (i : ℕ) : ℕ := tgetN 377799608100170025 5 i

def BW (i : ℕ) : ℕ := tgetN 638094651280368975 5 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 16 := rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 16 := rfl

theorem C_W (s : Fin 42) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 16 := rfl

def gcV (k : ℕ) : ℕ := ctabN 4095 1 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 24798853357824 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 7

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 156056971968534 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 7

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 4757025 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 9838920 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 12) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

def Dm (i j : Fin 12) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 12) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

def par (s : Fin 42) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 42) (i j : Fin 12) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 12) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 12) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 42) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

theorem F_attained (v : V) : ∃ k : Fin 12, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)
  omega

noncomputable def fi (v : V) : Fin 12 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 12) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

theorem piece_iff (v : V) (i : Fin 12) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 11) 12

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 12

def ehV (k : ℕ) : ℕ := ctabN 4094 1 k

def ekV (k : ℕ) : ℕ := ctabN 2048 1 k

def fin_prevK : PLift (∀ i : Fin 12, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 12, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 12, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 12, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

def cf1V (k : ℕ) : ℕ := ctabN 29426056988863748762521744970253990829256066510934176001822600036318100560407968386275348229992633741143667778298278023167486013506885247240710936607752437316531414940922058270772928575493317292115792466097190545238257115022762117582348477646099545610211448901156527854310907676978946495686973870070543215191872405377718018317411186032771072 8 k

def cf2V (k : ℕ) : ℕ := ctabN 18658343186850147159266303211495005832867046791175731778488958427355335809713933929402356517437515400819598070000936495601252151372617778714759810069003911657018334292785150259709492537895011382451230022421989508121051991814765340004060224047262916607848447868655226200727910136028052921782064446309533567634689744985697947175007474063966208 8 k

def cf3V (k : ℕ) : ℕ := ctabN 2383335039111357945701243362552694100201167809689874784351708937034381575845661988146783978831032550795542600026063390295901136317956392588600206259277061377304516647281900041874440575063179335746252659585754483120021842960346308128546034853653007590371328 6 k

def cf0V (k : ℕ) : ℕ := ctabN 574596421367052447358872254618977892620521859834513255796550514197072989135463969354790764332903327643223752395969743516511606380976263848296959069651450742281034188418158696535153606557316895346225737567829964644750795719003639723274649380755011031040 6 k

def cf1 (i j : Fin 12) : ℤ := (cf1V (j.val + 12 * i.val) : ℤ)

def cf2 (i j : Fin 12) : ℤ := (cf2V (j.val + 12 * i.val) : ℤ)

def cf3 (i j : Fin 12) : ℤ := (cf3V (j.val + 12 * i.val) : ℤ)

def cf0 (i j : Fin 12) : ℤ := (cf0V (j.val + 12 * i.val) : ℤ)

def certG (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

def certC (s : Fin 42) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (9 - Cc s i)

def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW j)))

def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 25))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

def certCK0 : PLift (allI 0 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 10 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK2 : PLift (allI 20 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK3 : PLift (allI 30 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK4 : PLift (allI 40 2 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 42) : certS s = true := by
  rcases (show s < 10 ∨ (10 ≤ s ∧ s < 20) ∨ (20 ≤ s ∧ s < 30) ∨ (30 ≤ s ∧ s < 40) ∨ 40 ≤ s by omega) with h | h | h | h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK2.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK3.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK4.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

theorem certG_ok (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

theorem certC_ok (s : Fin 42) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 12) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

def lev (s : Fin 42) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 42) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

def Rb (s : Fin 42) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 42) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 42) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 42) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 42) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 42) (i : Fin 12) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 12) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 12) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 42) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

theorem par_piece (s : Fin 42) (i : Fin 12) (n u : ℤ) (hn : 9 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 9 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

def cbK : PLift ((allR 42 fun s => allR 12 fun i => Nat.ble (CW s i) 25 && Nat.ble 16 (Nat.add (CW s i) 9)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 42) (j : Fin 12) : -9 ≤ Cc s j ∧ Cc s j ≤ 9 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 9)) (1 * n + 9) ×ˢ
    (Finset.Icc (-(1 * n + 9)) (1 * n + 9) ×ˢ Finset.univ)

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 6 = 13 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-13) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 13 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-13)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 6 = 13 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-13) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 13 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-13) := box_pairsK.down

theorem coord_le (x y : ℤ) (s : Fin 42) :
    13 * x ≤ 2 * F (x, y, s) + 18 ∧
    13 * (-x) ≤ 2 * F (x, y, s) + 18 ∧
    13 * y ≤ 2 * F (x, y, s) + 18 ∧
    13 * (-y) ≤ 2 * F (x, y, s) + 18 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 6 =
      13 * x + 1 * Cc s 5 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 11 =
      13 * (-x) + 1 * Cc s 0 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 0
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 9 + 1 * pot (x, y, s) 10 =
      13 * y + 1 * Cc s 9 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 9
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 9
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 3 + 1 * pot (x, y, s) 4 =
      13 * (-y) + 1 * Cc s 3 + 1 * Cc s 4 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 3
  have r3 := le_F (x, y, s) 4
  have k3 := Cbound s 3
  have l3 := Cbound s 4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

noncomputable def PF (s : Fin 42) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 42) (i : Fin 12) (n : ℤ) (hn : 9 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

def inner (s : Fin 42) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 42) (i : Fin 12) (n : ℤ) (hn : 9 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 42 × Fin 12, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

def S (n : ℤ) : ℤ := ∑ p : Fin 42 × Fin 12, inner p.1 p.2 n

def LqV (k : ℕ) : ℕ := ctabN 13859810971329921876946395 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 30429013318069275 5 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 13

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 973728426178216800 5 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 13

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (91 : ℤ) = gc i * Lq i ∧ 91 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 91 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (91 : ℤ) = gc i * Lq i ∧ 91 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 91 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 42) (i : Fin 12) (n : ℤ) :
    inner s i (n + 91) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 91 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 91 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 91) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 91) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 91) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 42 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 91) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 91 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 91 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

def uhPV (k : ℕ) : ℕ := ctabN 2236962 2 k

def uhMV (k : ℕ) : ℕ := ctabN 43631413800 3 k

def ukPV (k : ℕ) : ℕ := ctabN 8947848 2 k

def ukMV (k : ℕ) : ℕ := ctabN 5453926725 3 k

def dhV (k : ℕ) : ℕ := ctabN 2598166467864544729293 6 k

def dkV (k : ℕ) : ℕ := ctabN 999827042893280195427 6 k

def mhkV (k : ℕ) : ℕ := ctabN 4095 1 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 0 1 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 150548850949374365759784685131524240601402461074964745468081891312262479674014452672195018914824538350161101952958785055465092115577668741232404105199960142283081957353498712663847690508686662825396219526876797887333691562215336799584894000509050281006163869810295242169524034357832094504130439935977184928055135088559450669709530513000714526889109280952652433853099985074559748233078518619959382572353303740750043298379089223427394368328644211038586078307627897131074235810348943894359906488103962392623129093297208207389450212874166614649540968286263261292090867915805880197701194906106065061399840621559686048240560323031835714570380479704089008885603564559715571047083639628149690995825877691015342009817880179607162746365702129933566419283621066526956775 5 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 1350545320169917459008574872359464499440719830804090738305078347975382359948791172823189068418927661048410310294553025461975351707156944067371928038820753664884297060353914405397340348349586202276581092175148778286430394772210071495034777592773234657321541477734014468310577035752390807600715335680868325752444326164775893111304885177959638358544517846377449358216440687593733572437354373133199381791769970994027835390712171719128747660113157331234894897576967799329889144370482446562409648430877639027833372595706161833693655519192561112133775282275406535794640347884554573719791034135715150091615632393084967654586161338243199163067549724289666632958495870830784387944293493870293172147440643285661459564259368269014155763539935617554577126841864577563394199536842862668979585572760976306883626011695902119917343308753082729852624761353441268247084236802689784892944117789419988270536699197027190626631866511 6 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 7766197123920823195134145962611001310337878478289686279102676670342508856540248772189096158354192513140257460850295171560819087102611259703840293037187976230071193529560752446960727628890031637282700563058714132347563844639461986924123434440979495032271298085335334958868394509808034454258165928896291712841684287444484659158399088280678201307704195680171601900537066306739919304153058565090152057311004419385620820944568800205408525390212270679883850113433266446796632204063935251778021700790906084637810101672446220545549215771648652990674605445899068435531714056969606228433535744254986408731749184950101022138296679552374969658434881878449363957472972818694324470392428760628796785244477608795905123268663236231812339565242750162068375654693284400398228888876847862546014236801571162652952909503230887190330058864228627397813054880164907238983683377410585031573888697121421199925407427026077526792612352896 6 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 184895525628511138379773146552794152463594998772511458189823934228377942124453391692337757851878877083250440597197481930541058096150845919947183310799936117593947338265816036715632927360522904877018231790854738562544071593142094803102866154359313867503298054867542684164353628717296125910209786805119879275422453253527721652349585725867820237957672213168695133087011911757980667164590587607540956460642552922386245891398770429997242030790918329623532082705818042995720037716239161472645990498225979971469823204509915838087146001892917408666803976426966395618428674034086501219213153001490521582722410155160660630403701039683920377998891183987506691363582203716170901845553710453474094613626555233706117216831931812086114940646565686664378287316604760648810976 5 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 5393137280232023850459212143575602912164123257620263776042767955693633100494118171341071677824061323168274052813888646203724895798360320313998370926003349955879661835756321654924122091184848126853296232711169092832000954499128585375414636085382062994055058557257845050280847293416367350239236147256097462242296485981249565634758964000300337603377420264559830480331743534075492040775031102957591508150547647991488884523552905290828161569070658463168141406519899421276840207696043557499752455427690718681664786239779330668946177787240449180813822275611747206873753433102810077754040530113850811905033605173747574231567738395158688445015431924899508017471874588262987470824506900301108905047280483370938749869480104959702143405540835123557150770436062026151950 5 (Nat.add i (Nat.mul 12 s))

noncomputable def pieceOK : Bool :=
  allR 42 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 25 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 42) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (9 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 42) (i : Fin 12) (r : ℕ) :
    ((9 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (9 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 42) (i : Fin 12) (r : ℕ) (hr : r < 91) :
    inner s i ((9 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (91 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 91 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((9 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (9 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((9 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((9 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 1403648548481061099098219592 7 k

def tblV (k : ℕ) : ℕ := ctabN 1402728718433965168063153542 7 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

def dv (t : ℕ) : ℕ := dtabV (t % 13)

def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 13) + tblV ((n - 1) % 13)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 13) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 13 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 13 - 1 = n - 1 + 13 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 13)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 91) = b n + 7 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 91 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 91 - 1 = n - 1 + 13 * 7 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 13)]
  ring

theorem b_res (k j : ℕ) (hj : j < 13) : b (13 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (13 * k + (1 + j) < 1) by omega),
    show 13 * k + (1 + j) - 1 = j + 13 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 13), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

noncomputable def periodR (r : ℕ) : Bool :=
  (allR 42 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 42 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 9 r)) &&
    Nat.beq (sumR 42 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 7 (dv (Nat.add 8 r)))

def periodK0 : PLift (allI 0 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 2 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 4 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 6 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 8 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 10 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 12 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 14 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 16 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 18 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 20 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 22 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 24 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 26 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 28 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 30 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 32 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 34 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 36 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 38 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 40 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK21 : PLift (allI 42 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK22 : PLift (allI 44 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK23 : PLift (allI 46 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK24 : PLift (allI 48 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK25 : PLift (allI 50 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK26 : PLift (allI 52 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK27 : PLift (allI 54 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK28 : PLift (allI 56 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK29 : PLift (allI 58 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK30 : PLift (allI 60 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK31 : PLift (allI 62 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK32 : PLift (allI 64 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK33 : PLift (allI 66 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK34 : PLift (allI 68 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK35 : PLift (allI 70 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK36 : PLift (allI 72 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK37 : PLift (allI 74 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK38 : PLift (allI 76 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK39 : PLift (allI 78 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK40 : PLift (allI 80 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK41 : PLift (allI 82 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK42 : PLift (allI 84 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK43 : PLift (allI 86 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK44 : PLift (allI 88 2 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK45 : PLift (allI 90 1 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 91) :
    (∀ s, s < 42 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 42 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (9 + r) ∧
    (sumR 42 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 7 * dv (8 + r) := by
  have h : periodR r = true := by
    rcases (show r < 2 ∨ (2 ≤ r ∧ r < 4) ∨ (4 ≤ r ∧ r < 6) ∨ (6 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 10) ∨ (10 ≤ r ∧ r < 12) ∨ (12 ≤ r ∧ r < 14) ∨ (14 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 18) ∨ (18 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 22) ∨ (22 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 26) ∨ (26 ≤ r ∧ r < 28) ∨ (28 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 34) ∨ (34 ≤ r ∧ r < 36) ∨ (36 ≤ r ∧ r < 38) ∨ (38 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 42) ∨ (42 ≤ r ∧ r < 44) ∨ (44 ≤ r ∧ r < 46) ∨ (46 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 50) ∨ (50 ≤ r ∧ r < 52) ∨ (52 ≤ r ∧ r < 54) ∨ (54 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 58) ∨ (58 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 62) ∨ (62 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 66) ∨ (66 ≤ r ∧ r < 68) ∨ (68 ≤ r ∧ r < 70) ∨ (70 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 74) ∨ (74 ≤ r ∧ r < 76) ∨ (76 ≤ r ∧ r < 78) ∨ (78 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 82) ∨ (82 ≤ r ∧ r < 84) ∨ (84 ≤ r ∧ r < 86) ∨ (86 ≤ r ∧ r < 88) ∨ (88 ≤ r ∧ r < 90) ∨ 90 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK8.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK9.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK10.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK11.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK12.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK13.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK14.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK15.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK16.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK17.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK18.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK19.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK20.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK21.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK22.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK23.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK24.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK25.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK26.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK27.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK28.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK29.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK30.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK31.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK32.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK33.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK34.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK35.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK36.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK37.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK38.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK39.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK40.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK41.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK42.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK43.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK44.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK45.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 42) (hi : i < 12) (hr : r < 91) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 42 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 42 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 42]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 91) : S ((9 : ℤ) + r) = b (9 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 91) : Gs ((9 : ℤ) + r) = ((7 * dv (8 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

theorem inner_nonneg (s : Fin 42) (i : Fin 12) (n : ℤ) (hn : 9 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 9 + t := ⟨(n - 9).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 91
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 91) (by omega) (by omega)
      have e : (9 : ℤ) + t = (9 + (t - 91 : ℕ)) + 91 := by
        push_cast [Nat.cast_sub (by omega : 91 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 9 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem grow (n : ℕ) (hn : 9 ≤ n) : (7 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 9) % 91 < 91 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((9 : ℤ) + (((n - 9) % 91 : ℕ) : ℤ)) + 91 * (((n - 9) / 91 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (8 + (n - 9) % 91) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 9 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 100
    · obtain ⟨r, rfl⟩ : ∃ r, n = 9 + r := ⟨n - 9, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 91) (by omega) (by omega)
      have h2 := S_shift ((n - 91 : ℕ) : ℤ)
      have h3 := b_shift (n - 91) (by omega)
      have h4 := grow (n - 91) (by omega)
      rw [show n - 91 + 91 = n by omega] at h3
      rw [show ((n - 91 : ℕ) : ℤ) + 91 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

theorem small_box (x y : ℤ) (s : Fin 42) (h : F (x, y, s) ≤ 8) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 64) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 2) (Nat.mul (BW i) 2)) 16) (Nat.add (Nat.mul 16 a) (Nat.mul 16 b))

theorem pot_box (a b : ℕ) (s : Fin 42) (i : Fin 12) :
    pot ((a : ℤ) - 2, (b : ℤ) - 2, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 42) : F ((a : ℤ) - 2, (b : ℤ) - 2, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 2, (b : ℤ) - 2, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 2, (b : ℤ) - 2, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 2, (b : ℤ) - 2, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 2, (b : ℤ) - 2, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 2, (b : ℤ) - 2, s) ⟨k, hk⟩
      omega
    omega

noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 5 fun a => sumR 5 fun b => sumR 42 fun s => cond (Nat.beq (FN a b s) f) 1 0

noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

def smallK0 : PLift (allI 0 9 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 9) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

def ib (q : ℕ × ℕ × Fin 42) : V := ((q.1 : ℤ) - 2, (q.2.1 : ℤ) - 2, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 8) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 5 ×ˢ (Finset.range 5 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 42 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 2).toNat, (y + 2).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 2).toNat (y + 2).toNat s
        rw [show (((x + 2).toNat : ℕ) : ℤ) - 2 = x by omega,
          show (((y + 2).toNat : ℕ) : ℤ) - 2 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 42]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 9 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 9 ∨ 9 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1


def drec_baseK : PLift (∀ t : ℕ, t < 13 → dv (t + 14) + dv (t + 0) = dv (t + 13) + dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 13 → dv (t + 14) + dv (t + 0) = dv (t + 13) + dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 14) : ℤ) = (dv (t + 13) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 13 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 13, e 14]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 13) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

def recur_baseK : PLift (∀ q : ℕ, q < 13 → b (q + 15) + b (q + 1) = b (q + 14) + b (q + 2)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 13 → b (q + 15) + b (q + 1) = b (q + 14) + b (q + 2) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 15) : ℤ) = b (q + 14) + b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 13 ∨ 13 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 13 := ⟨q - 13, by omega⟩
      have h0 : (b (v + 15) : ℤ) = b (v + 14) + b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 14) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 13 = v + 14 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s2 : (b (v + 15) : ℤ) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 13 = v + 15 from Nat.add_assoc _ _ _,
          show v + 2 - 1 = v + 1 from Nat.add_sub_assoc (by decide : 1 ≤ 2) v] at h
        exact_mod_cast h
      have s14 : (b (v + 27) : ℤ) = b (v + 14) + dv (v + 13) := by
        have h := b_step (v + 14) (le_trans (by decide : 1 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 13 = v + 27 from Nat.add_assoc _ _ _,
          show v + 14 - 1 = v + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 28) : ℤ) = b (v + 15) + dv (v + 14) := by
        have h := b_step (v + 15) (le_trans (by decide : 1 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 13 = v + 28 from Nat.add_assoc _ _ _,
          show v + 15 - 1 = v + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) v] at h
        exact_mod_cast h
      show (b (v + 28) : ℤ) = b (v + 27) + b (v + 15) - b (v + 14)
      linear_combination s15 - (1) * s14 - (1) * s2 - (-1) * s1 + h0 + hd

theorem recur : ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) + a (n - 13) - a (n - 14) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
  rw [show q + 15 - 1 = q + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) q, show q + 15 - 13 = q + 2 from Nat.add_sub_assoc (by decide : 13 ≤ 15) q, show q + 15 - 14 = q + 1 from Nat.add_sub_assoc (by decide : 14 ≤ 15) q]
  simp only [a_eq_b]
  exact b_recur q

def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

def gfL (n : ℕ) : ℕ := Nat.add (b n) (bk n 14)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 1) (bk n 13)) (ind n 0)) (Nat.mul 5 (ind n 1))) (Nat.mul 5 (ind n 2))) (Nat.mul 5 (ind n 3))) (Nat.mul 6 (ind n 4))) (Nat.mul 5 (ind n 5))) (Nat.mul 4 (ind n 6))) (Nat.mul 10 (ind n 7))) (Nat.mul 4 (ind n 8))) (Nat.mul 5 (ind n 9))) (Nat.mul 6 (ind n 10))) (Nat.mul 5 (ind n 11))) (Nat.mul 5 (ind n 12))) (Nat.mul 5 (ind n 13))) (ind n 14)

def gfK : PLift ((allR 15 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

theorem gf_low (n : ℕ) (hn : n < 15) :
    1 * (b (n) : ℚ) - 1 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) - 1 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 1 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 5 + (if n = 2 then (1 : ℚ) else 0) * 5 + (if n = 3 then (1 : ℚ) else 0) * 5 + (if n = 4 then (1 : ℚ) else 0) * 6 + (if n = 5 then (1 : ℚ) else 0) * 5 + (if n = 6 then (1 : ℚ) else 0) * 4 + (if n = 7 then (1 : ℚ) else 0) * 10 + (if n = 8 then (1 : ℚ) else 0) * 4 + (if n = 9 then (1 : ℚ) else 0) * 5 + (if n = 10 then (1 : ℚ) else 0) * 6 + (if n = 11 then (1 : ℚ) else 0) * 5 + (if n = 12 then (1 : ℚ) else 0) * 5 + (if n = 13 then (1 : ℚ) else 0) * 5 + (if n = 14 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

theorem gf_high (q : ℕ) :
    1 * (b (q + 15) : ℚ) - 1 * (if 1 ≤ q + 15 then (b (q + 15 - 1) : ℚ) else 0) - 1 * (if 13 ≤ q + 15 then (b (q + 15 - 13) : ℚ) else 0) + 1 * (if 14 ≤ q + 15 then (b (q + 15 - 14) : ℚ) else 0) =
      (if q + 15 = 0 then (1 : ℚ) else 0) * 1 + (if q + 15 = 1 then (1 : ℚ) else 0) * 5 + (if q + 15 = 2 then (1 : ℚ) else 0) * 5 + (if q + 15 = 3 then (1 : ℚ) else 0) * 5 + (if q + 15 = 4 then (1 : ℚ) else 0) * 6 + (if q + 15 = 5 then (1 : ℚ) else 0) * 5 + (if q + 15 = 6 then (1 : ℚ) else 0) * 4 + (if q + 15 = 7 then (1 : ℚ) else 0) * 10 + (if q + 15 = 8 then (1 : ℚ) else 0) * 4 + (if q + 15 = 9 then (1 : ℚ) else 0) * 5 + (if q + 15 = 10 then (1 : ℚ) else 0) * 6 + (if q + 15 = 11 then (1 : ℚ) else 0) * 5 + (if q + 15 = 12 then (1 : ℚ) else 0) * 5 + (if q + 15 = 13 then (1 : ℚ) else 0) * 5 + (if q + 15 = 14 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 15) : ℤ) = b (q + 14) + b (q + 2) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 15 - 1 = q + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) q, show q + 15 - 13 = q + 2 from Nat.add_sub_assoc (by decide : 13 ≤ 15) q, show q + 15 - 14 = q + 1 from Nat.add_sub_assoc (by decide : 14 ≤ 15) q, show 1 ≤ q + 15 from le_trans (by decide : 1 ≤ 15) (Nat.le_add_left 15 q), show 13 ≤ q + 15 from le_trans (by decide : 13 ≤ 15) (Nat.le_add_left 15 q), show 14 ≤ q + 15 from le_trans (by decide : 14 ≤ 15) (Nat.le_add_left 15 q), show ¬ q + 15 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 15) (Nat.le_add_left 15 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 14 - X ^ 13 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) - C 1 * (A * X ^ 13) + C 1 * (A * X ^ 14) := by
  simp only [map_one]
  ring

open PowerSeries in
theorem gf_num : (X ^ 14 + 5 * X ^ 13 + 5 * X ^ 12 + 5 * X ^ 11 + 6 * X ^ 10 + 5 * X ^ 9 + 4 * X ^ 8 + 10 * X ^ 7 + 4 * X ^ 6 + 5 * X ^ 5 + 6 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 5 + X ^ 2 * C 5 + X ^ 3 * C 5 + X ^ 4 * C 6 + X ^ 5 * C 5 + X ^ 6 * C 4 + X ^ 7 * C 10 + X ^ 8 * C 4 + X ^ 9 * C 5 + X ^ 10 * C 6 + X ^ 11 * C 5 + X ^ 12 * C 5 + X ^ 13 * C 5 + X ^ 14 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 - X ^ 13 - X + 1) =
      X ^ 14 + 5 * X ^ 13 + 5 * X ^ 12 + 5 * X ^ 11 + 6 * X ^ 10 + 5 * X ^ 9 + 4 * X ^ 8 + 10 * X ^ 7 + 4 * X ^ 6 + 5 * X ^ 5 + 6 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 15 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
    linarith [gf_high q]

end Count
end OMA.S_oeis_a315487
theorem OMA.solution : type_of% @OMA.S_oeis_a315487.main :=
  ⟨OMA.S_oeis_a315487.Count.gf, OMA.S_oeis_a315487.Count.recur⟩
