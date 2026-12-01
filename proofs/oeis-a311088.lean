import OMAStatements.S_oeis_a311088

namespace OMA.S_oeis_a311088






abbrev V := ℤ × ℤ × Fin 48

def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 664423955052788700
  | 1 => 778466646378010359
  | 2 => 741277900059857622
  | 3 => 704159522485817013
  | 4 => 669292944723364500
  | 5 => 555250324265103159
  | 6 => 592441338325986072
  | 7 => 629632283667392313
  | 8 => 666821029985545050
  | 9 => 703939407559585659
  | 10 => 518277292679191122
  | 11 => 481086276470824563
  | 12 => 778430327060847384
  | 13 => 595092579759406575
  | 14 => 741239346285960984
  | 15 => 704050599967808247
  | 16 => 704086919284971222
  | 17 => 666968541710930613
  | 18 => 629813880253207188
  | 19 => 594947302490754675
  | 20 => 632138283265641075
  | 21 => 669329299474007634
  | 22 => 518131982124542709
  | 23 => 555322996185425622
  | 24 => 592477657643149047
  | 25 => 629668602984555288
  | 26 => 666859583759441688
  | 27 => 704048330077594425
  | 28 => 704012010760431450
  | 29 => 520601695691625009
  | 30 => 557756357149348434
  | 31 => 592622934911800947
  | 32 => 555431954136914547
  | 33 => 518240937928547988
  | 34 => 518204618611385013
  | 35 => 481013604550502100
  | 36 => 595056260442243600
  | 37 => 557865315100837359
  | 38 => 666895938510084822
  | 39 => 629777560936044213
  | 40 => 594983621807917650
  | 41 => 632174638016284209
  | 42 => 592513976960312022
  | 43 => 629704922301718263
  | 44 => 520674298892470800
  | 45 => 557792676466511409
  | 46 => 592586615594637972
  | 47 => 555395599386271413
  | _ => 0

def Ac (i : Fin 12) : ℤ := tget 374527567799396550 5 16 i.val

def Bc (i : Fin 12) : ℤ := tget 746289897108871500 5 16 i.val

def Cc (s : Fin 48) (i : Fin 12) : ℤ := tget (CcT s.val) 5 16 i.val

def AcN (i : ℕ) : ℕ := tgetN 374527567799396550 5 i

def BcN (i : ℕ) : ℕ := tgetN 746289897108871500 5 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem Ac_eq (i : Fin 12) : Ac i = (AcN i.val : ℤ) - 16 := rfl

theorem Bc_eq (i : Fin 12) : Bc i = (BcN i.val : ℤ) - 16 := rfl

theorem Cc_eq (s : Fin 48) (i : Fin 12) : Cc s i = (CcN s.val i.val : ℤ) - 16 := rfl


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

theorem cls (P : Fin 48 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47]

def dl (e : Fin 48 × Fin 48 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 48 × Fin 48 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem shift (x y : ℤ) (e : Fin 48 × Fin 48 × ℤ × ℤ) (j : Fin 12) :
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

theorem farkas (x y : ℤ) (s : Fin 48) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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

def fdN (i j f : ℕ) : ℕ := tgetN 51750986134424526496254516998299692926204574716863281414880894634677906746885859493177354020670103863563150234127838115542148943501540075197753326818384850389587951182346710031495954707987318245366393064028701880256873522787185720265515744649934456107594027633037155874969537570143906277778083393591717073840845186618430702340384908094084580369406772616247554032552022507104363185615197630767892315779420017597229828150011577787020796519312311109715708781436393925526864332325172776665636478266000683619306532255917064489505515315733210223795603330643485953817602772846990108792622131524718871229263167803055126052019938660526055745639086564872697997889551598450823260923010934001978537462763686129347926823720625428575980430914638794860192035978446046381058072815749802293126877875833292410405704398480854019870138902178725522358622605991567214059017860976949589436003904718607797067917389629166056642878278542557665176590445320305495982580433858233795347659755693837954234998171345486706182524875293706969562770245390913720494617337039547274529722133356174122923901311786660373693494618534280979167463941352023788026710202101692640894423365140860427395584942785904222785668717508147887200292243630495164128940287668087138146778808548043720715895367850193954215048983091594715701514209448073424373545055536736013526825438411279500980841007697539202231994123156447019060644487209998746019190027937098789310130489409005353702979360059560793506724236312460735434559350626770134073917287916063222310347212771664992548483531509027263885854858331066988244305439601087402893643281615916740103996251440257322261464856209925036419380089077749029905535383474791493587220505951567020206286775056315160793780870465230098776259393337205236191574082512332075771735032394819872940343983067781720559820342324506960028480283025077328882749566168704579318375233343143423222485965933168175262185381659260044038845523175177749185327258480725751450270627584807429524360890879352316511406576391608107007911926516132957126996633589259868191670530179065042878058714336591872 8 ((i * 12 + j) * 6 + f)

def fd (i j : Fin 12) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 1 % 12, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 12) : ℤ := fd i j 2

def fm2 (i j : Fin 12) : ℤ := fd i j 3

def fm0 (i j : Fin 12) : ℤ := fd i j 4

def fmj (i j : Fin 12) : ℤ := fd i j 5

def srcv (p : ℕ) : ℕ := tgetN 9663904399623602725962263154622637843149513092408119459356397166521969379063604777298134626142816204486484837130076140058210684653589989708833054015374667256137140979172653470499194204068121628267389938256778064839773384336325811427730723873432488591303896801700473334411149071988860513888979441318049123546529124547737944064 6 p

def dstv (p : ℕ) : ℕ := tgetN 9445036281568712918899890015628714001543369198347888450193255834474445081096012906813433323175299661090864057643496743182308926648847437359367126479121443431733351641358938082077027279975589209773551312696530715302492827409587772627229609758730814476343324373119619965975134169569632290821505467800284634338388765898145059521 6 p

def dxv (p : ℕ) : ℕ := tgetN 782847530325341148608591809004825260972691807984566031765523097817260528574053900511276693852291171058275649 2 p

def dyv (p : ℕ) : ℕ := tgetN 782847527591277873000129351114599810551004472580846838819738851389988195870992392354449566745129485277156740 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 475678783752264816470342770666367010651480486557096404214334270220613924124270911529261388719368888511129867020836837747722258245018742830745002754545153014712890657866719609862055540795713825845915528376542005400399931100771974098487070183147939063371011731648633097524642699160446543869668259285920533825305517019383139096232636596742071736239275863304400008378913605516703015100445054612566443925777403875357617589473800207663903328624540036467916617059701214252507199785827346651169121520093125729394851044664135104438450440245702157534384965671746392205368095057130157123871388596185525750397830748689703692602098678507556994064882639870571321270245676998663222900725537924227933324753989809051017471232973152496383282862139714271665840289804868759551392171114746918507405160585238803442268933078194376558488877248867454736338687793025240343190938000885093440654430954760112403212458633812046406972424219031372676406233361770840793552201488506275246375549036778021058246721083452028710577757091681726084976578309222951340905808597025732023451696911323232882792230544325750621628578373417882207412274275721635426248251165813231325305709142231445065016530596638453733040518382067749879431375461931853114983678433427316948493784618578374166257262788172121623085021772058285096965127672873385302807576400496829618430453537966968690740220808524196117861782345464786245596116701520358762318299744714173453390834706782621853204202124043919096312189656251050067888495847694604512093259471549429475227789428040112754824800516423136343862186305183078485209459003207171035176297508822418651130551940711622362946955499693866733222309700883931823818174318398089548172138965902034508765805579820019490225449018314331031137287799250461155306463372267619250517262692751367392462982747923839619573709400938766630618677472482495925273559792811662496670611733176159720235299034395183867579277185119847033126211956946806765578024219258746077658957271897959786738794767982518584886109931244064688248485679075421366994398929598118296439298470012953528715791629581954544440985996679227984895793535205281510544035747555162741236403350169077201919026581731839647114215327924479976447587352285979144941002926074782189692087487146598085004452553229829471037539339935493691006012358167885401924591197632348341943933739799804199228378391759779814327464372682083040469851165458867074648805510360311480861716158864705354833007459619228136713607286241374301237049843665502474269253789248413032395285142427542003193100256721223507273264488493644469737776746521957824032722390347107401921169561335415101106130072036594656917166455 4 (p * 12 + j)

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
      fdN i j 4 * 38)

def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

def farOK : Bool := (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 48).all fun s => (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farCN s i j

def dlOK : Bool :=
  (List.range 180).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 12).all fun j =>
      dlvN p j + 1 * AcN j + 16 * dxv p + 1 * BcN j + 16 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 32 + CcN (dstv p) j + 8

def farCert (s : Fin 48) (i j : Fin 12) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (22 - Cc s i)

theorem far (s : Fin 48) (i j : Fin 12) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 21 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 22 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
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

def ok0 (s : Fin 48) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  (List.range 180).any fun p =>
    Nat.beq (srcv p) s.val && Nat.ble (Nat.add (dlvN p i.val) 1) 8 &&
      Nat.ble (Nat.add (dlvN p (nxt i).val) 1) (Nat.add c1.val 8) &&
      Nat.ble (Nat.add (dlvN p (prv i).val) 1) (Nat.add c2.val 8)

def ruleOK (s : Fin 48) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  ok0 s i c1 c2 ||
  decide (c1.val ≤ 1 ∧ ¬ gdN i ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i))) ||
  decide (c2.val ≤ 1 ∧ ¬ gdP i ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i))) ||
  decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < crU0 i ∧
    crU1 i * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
      crU2 i * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + crU0 i * Cc s i ≤ crU0 i * 21)

theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h : ∀ q : ℕ, q < 8 → ∀ s : Fin 48, s.val / 6 = q → ∀ i c1 c2, ruleOK s i c1 c2 = true := by
    intro q hq
    interval_cases q <;> decide +kernel
  exact fun s => h _ (by have := s.isLt; omega) s rfl

theorem far_cert (s : Fin 48) (i j : Fin 12) (hij : nonadj i j) : farCert s i j := by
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

theorem edge_at (p : ℕ) (hp : p < 180) :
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

theorem edge_tab (p : ℕ) (hp : p < 180) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 48) (i : Fin 12) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 21)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 21 < pot (x, y, s) i) : False := by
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

theorem far_step (s : Fin 48) (i : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 21 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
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
    have hlen : p_idx < 180 := List.mem_range.1 hp_mem
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hp_ok
    obtain ⟨hsrc, hdiN, hdnN, hdpN⟩ := hp_ok
    have hdi := dlv_neg _ _ hdiN
    have hdn := dlv_le _ _ _ hdnN
    have hdp := dlv_le _ _ _ hdpN
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hl : p_idx < E.length := (show E.length = 180 by decide +kernel) ▸ hlen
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

theorem far_desc (v : V) (hF : 21 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

theorem farkas_ub (x y : ℤ) (s : Fin 48) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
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

theorem box_c0 : ∀ s : Fin 48, 0 < 4 * (Cc s 2 - 21) + 10 * (Cc s 11 - 21) + 0 * (Cc s 0 - 21) + 84 * 4 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 48, 0 < 6 * (Cc s 5 - 21) + 4 * (Cc s 7 - 21) + 0 * (Cc s 0 - 21) + 76 * 4 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 48, 0 < 10 * (Cc s 3 - 21) + 4 * (Cc s 7 - 21) + 0 * (Cc s 0 - 21) + 76 * 4 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 48, 0 < 6 * (Cc s 9 - 21) + 4 * (Cc s 11 - 21) + 0 * (Cc s 0 - 21) + 76 * 4 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 48, 0 < 6 * (Cc s 5 - (-1)) + 6 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

theorem near_box (x y : ℤ) (s : Fin 48) (hF : F (x, y, s) ≤ 21) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 2 11 0 21 4 10 0 1 0 4 84 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 7 0 21 6 4 0 (-1) 0 4 76 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 7 0 21 10 4 0 0 1 4 76 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 11 0 21 6 4 0 0 (-1) 4 76 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 6 6 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

def hint (a b s : ℕ) : ℕ := 1734886861054622634533953430884602935690888071536353900914439399292129874432636989988211131393512633221017655307781121311870960675733214731700628210908609661952889703060779307683525920898269951313015940893038187734373355561745507449382292963868359935332820531085988402554194646785201598348347728196000466612955507530864637814226419535324385618341198229656515596328510717273817869224007136718645250762555577187932204253440247284063034049178100319530583544416287978719146701420992454234994673095940600414701538074173595013854643382194665526687297158618462374319056259779467412637015430454892837159430792420924530404872691258314577504924151681893123148886247051540692918474036512082464214430050343953174209326221081499530965924588977798732937674380290306441559769968713724385536411030560411007209663401498162767879291265377052365433293147481455592940333610335716302443675040221847631653957978789409205030112756822459575492009299377349948245699893274846419279887200477987039250735381088250188727004350157454051318067417059842133603921740485519553731429360355789383194597487274477181321444189866938483694551188830997563844567722028102516399546590652906160016456100985512744447036233991698913118538278979279017095311300758246523454452922776114549770608455446079373585789844871559979661272418604058739097213066737038089407593928598215728472931042885641606549483404210999074166304442307207149152538312264351549179899194122525749364174913501549484738301323660572283342840296071085546392784576275302619440686104774073210208123426196314054840014553674774491447119762270968839332476083729503782085593930822423122689253756001520830828530446767397419440489905745125376980934836394787352994107908198454433937876341613294241773512511401939211339817220116013207442996271865179356644617664651678179408836746534004186182772881763784323445811786933422227635227899606205949759137334467238130550333099143172873322383663108308440833848187378791939767244032480636662601891241336879946706968218782810082237446971511444737757947600330577340083299990635404865357618962900285307426326599243133867879695688999495732496240631332661882602649897491460519330204470040264466111976325214048871918096546216513504251235192252030036141862136813390648725862216176078634486990982011881059346554249022372124173138141939790158185539357671428976065341773743454813932413526471795975975829682720082305263978590975098735572900013896908879532594937847384989705659858730563814245544196100207409694634899323515975598037540220895271113464281723949725791726899709365943197280816229269232516438398241943627640136106370270473686803251010941356864647741819127778554402766950134476478332252644956787577270628542525423290705957646047930678814506147804866167419585940596428234616413109358929088860856354851704284311365605074576400632071390731672957094723781127038983922303437368562009720915000934053577162548806360231937332427526916230495415843091329115355425753557905407702340977943913313952639642181366893006059372198277083902938353418893897092091207288876408866592560375939831506589808872109398368468129236968444920329926804943952276574577498632709491593594667123637663958875298077262640605108291106646082603950210383727963595192724736731298725194889638641188423415808179587987360969378245684946396321186120995370229220122620526212433105225534345517600633942977625784990269964123535125089249500412318753279046894220748515019485323384783305327738150874610373161282742936787710392718220102953048545015803866509988342823264755960862043470281213794115075774762423421992943020117524913086127935578494784736908000250991949829310348621765704223972705520815795220412753544956265424700436925572091540458615678724702711997434430243749182460760125121224320865505246021075700360793910756124068056538197378491990864838310050346756599338767556730169944253334554299546380184331693765780948313764430958840281694093681937150799630702327750363075400969007084196191771992414435331795590248470857435160583232810499727076799293467384163970459301105442605317902858717646119287201483172746792672997570811452017726679510951671332946108075100075987943834744703948886540820404011957147215018948971921132404629872844498118783150518439584110446549633987206186744442850620783585287795823619478000669829344650404850028919568623763584483426127195321457702734412442353523733187363299543741840980679986074480666595049534021832564033089077292815726501374770412273676693871578011741038622051610268404822678438486012833461645390922789782780738353784905371779433773648869336688562589540047332780106257708369615699999649618271447417874452728166363196531715986278342626767397376292937377053949757669811899075551837744437529107660895193547589623557504785440128245748208069865091924834771303909151522148819173696821671961788168788184743329840121655051963793576436744137565554814638966725996868731020074682982503568510783900553809278384207901865795428404262135618329962332997549552708647602119911872496167432439945802358498995046147787682732032196941825360547861227214474178142505137482821601559006042481699495657951529734609907897358399090052009392997788474585428365345007043197750094023954566990329112983004519649513191264420036872732693922494627096761151757724477305004656875545756197222779461785647194849490657909263182652395695440043972307623218446052939375050752 >>> (8 * ((a * 7 + b) * 48 + s)) % 2 ^ 8

def fnt (a b s : ℕ) (i : Fin 12) : ℕ :=
  tgetN 151381470133555200 5 i.val * a + tgetN 523143799443030150 5 i.val * b + tgetN 29818663917975984533588641206339155817326817811157432918433622091624890616096157854381828953183581638452860275162541158230358561879025045034404603500476349689857639339974016318117550883227694608114441536493127514627291848590143337215329035375078023618926652709119857697143308278538437559654132843193328931550265564768274607520646207515616016792303018174293970250896826419986707579890459487101715759875378348890394561459725782335150689552661893109453561142814504356918127719052002126737400507287448909476345327581585213116047703154588460501729100956024047549533564999469054796616860874957089945588660372335578415014400617586244477189310273542941187945892921875464809140442900796138267349113853756925122729570065157395042202326939213736882768098304406222446568714482555020609457490322478847210403728652784158387311171996587241959216190779736412866916415176698579588875421412108148133861142654725718827005864291970617348656604185574720745489444224601606344105818386891316462010046370981244865211559152678659619692192550996624066094703776188562722500054052066813054292707956962011220644589545304012336158737686396347681896340667412287601650842469677380586737026098518933672161020257966233925489659761491169782855057012 7 (s * 12 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)) (fnt a b s 10)) (fnt a b s 11)

theorem fnt_tab : ∀ s : Fin 48, ∀ i : Fin 12, (tgetN 151381470133555200 5 i.val : ℤ) = Ac i + 10 ∧
    (tgetN 523143799443030150 5 i.val : ℤ) = Bc i + 10 ∧
    (tgetN 29818663917975984533588641206339155817326817811157432918433622091624890616096157854381828953183581638452860275162541158230358561879025045034404603500476349689857639339974016318117550883227694608114441536493127514627291848590143337215329035375078023618926652709119857697143308278538437559654132843193328931550265564768274607520646207515616016792303018174293970250896826419986707579890459487101715759875378348890394561459725782335150689552661893109453561142814504356918127719052002126737400507287448909476345327581585213116047703154588460501729100956024047549533564999469054796616860874957089945588660372335578415014400617586244477189310273542941187945892921875464809140442900796138267349113853756925122729570065157395042202326939213736882768098304406222446568714482555020609457490322478847210403728652784158387311171996587241959216190779736412866916415176698579588875421412108148133861142654725718827005864291970617348656604185574720745489444224601606344105818386891316462010046370981244865211559152678659619692192550996624066094703776188562722500054052066813054292707956962011220644589545304012336158737686396347681896340667412287601650842469677380586737026098518933672161020257966233925489659761491169782855057012 7 (s.val * 12 + i.val) : ℤ) = Cc s i - Ac i * 3 - Bc i * 3 + 62 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 48) (i : Fin 12) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 3, (b : ℤ) - 3, s) i + (62 + 10 * a + 10 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 48) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 3, (b : ℤ) - 3, s) + (62 + 10 * a + 10 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

def nearOK : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 48).all fun s =>
    Nat.blt (83 + 10 * a + 10 * b) (FN a b s) || (a == 3 && b == 3 && s == 36) ||
      (Nat.blt (hint a b s) 180 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 20 ==
          FN a b s + 10 * dxv (hint a b s) + 10 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 21) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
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
    have hs0 : s = 36 := Fin.ext (by rw [h3]; rfl)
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
  by_cases hF : F v ≤ 21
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

def AW (i : ℕ) : ℕ := tgetN 374527567799396550 5 i

def BW (i : ℕ) : ℕ := tgetN 746289897108871500 5 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 16 := rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 16 := rfl

theorem C_W (s : Fin 48) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 16 := rfl

def gcV (k : ℕ) : ℕ := ctabN 11184810 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 39001164034560 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 5

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 132673807974435 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 29061060633 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 2

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 38008787652 3 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 2

def be (i : Fin 12) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

def Dm (i j : Fin 12) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 12) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

def par (s : Fin 48) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 48) (i j : Fin 12) (c u : ℤ) :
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

theorem par_inj (s : Fin 48) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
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

def cf1V (k : ℕ) : ℕ := ctabN 1277969100358219451943033884306934189830444846188468733906838088477190962711226195759544906176102811670080420225279302530747559380579603373936954531119243395618731673427297145706150198500115772539417648208738779136 5 k

def cf2V (k : ℕ) : ℕ := ctabN 185276787065654888710988091444129481032410839231668894122657876334052776494920054351776960798791927219303935581451725890553991306109877472213854610433591099529748547016955145475035760748034599253436214773714439168 5 k

def cf3V (k : ℕ) : ℕ := ctabN 179178681707890874968894838175035711808833535401255437864760907523307296495097882410719576427068096464596007164655635068590281762288640881567470938447295149823171397362298741659948578541120726519075076150016513024 5 k

def cf0V (k : ℕ) : ℕ := ctabN 6034717227860784467286396443494717344068878321803483446575292944791068952532925291051763083900342996437386912255298884545378984113772484478572281921867259518019020729057833504133445532003698688 5 k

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

def certC (s : Fin 48) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (14 - Cc s i)

def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW j)))

def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 30))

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

def certCK4 : PLift (allI 40 8 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 48) : certS s = true := by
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

theorem certC_ok (s : Fin 48) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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

def lev (s : Fin 48) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 48) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

def Rb (s : Fin 48) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 48) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 48) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 48) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 48) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 48) (i : Fin 12) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 48) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

theorem par_piece (s : Fin 48) (i : Fin 12) (n u : ℤ) (hn : 14 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 14 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

def cbK : PLift ((allR 48 fun s => allR 12 fun i => Nat.ble (CW s i) 30 && Nat.ble 16 (Nat.add (CW s i) 14)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 48) (j : Fin 12) : -14 ≤ Cc s j ∧ Cc s j ≤ 14 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 14)) (1 * n + 14) ×ˢ
    (Finset.Icc (-(1 * n + 14)) (1 * n + 14) ×ˢ Finset.univ)

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 6 = 16 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-16) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 16 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-16)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 6 = 16 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-16) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 16 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-16) := box_pairsK.down

theorem coord_le (x y : ℤ) (s : Fin 48) :
    16 * x ≤ 2 * F (x, y, s) + 28 ∧
    16 * (-x) ≤ 2 * F (x, y, s) + 28 ∧
    16 * y ≤ 2 * F (x, y, s) + 28 ∧
    16 * (-y) ≤ 2 * F (x, y, s) + 28 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 6 =
      16 * x + 1 * Cc s 5 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 11 =
      16 * (-x) + 1 * Cc s 0 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 0
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 9 + 1 * pot (x, y, s) 10 =
      16 * y + 1 * Cc s 9 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 9
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 9
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 3 + 1 * pot (x, y, s) 4 =
      16 * (-y) + 1 * Cc s 3 + 1 * Cc s 4 := by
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

noncomputable def PF (s : Fin 48) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 48) (i : Fin 12) (n : ℤ) (hn : 14 ≤ n) :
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

def inner (s : Fin 48) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 48) (i : Fin 12) (n : ℤ) (hn : 14 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 48 × Fin 12, (PF p.1 p.2 n).card := by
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

def S (n : ℤ) : ℤ := ∑ p : Fin 48 × Fin 12, inner p.1 p.2 n

def LqV (k : ℕ) : ℕ := ctabN 2998327925631520770600 6 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 11099579297128552969 6 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 24

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 2987228346334392217631 6 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 15

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (80 : ℤ) = gc i * Lq i ∧ 80 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 80 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (80 : ℤ) = gc i * Lq i ∧ 80 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 80 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 48) (i : Fin 12) (n : ℤ) :
    inner s i (n + 80) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 80 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 80 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 80) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 80) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 80) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 48 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 80) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 80 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 80 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

def uhPV (k : ℕ) : ℕ := ctabN 545261600 3 k

def uhMV (k : ℕ) : ℕ := ctabN 118799003814924 4 k

def ukPV (k : ℕ) : ℕ := ctabN 725083943023415300 5 k

def ukMV (k : ℕ) : ℕ := ctabN 827854995648 4 k

def dhV (k : ℕ) : ℕ := ctabN 774952448470916137632 6 k

def dkV (k : ℕ) : ℕ := ctabN 2373291873442180671498 6 k

def mhkV (k : ℕ) : ℕ := ctabN 4095 1 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 247270032812749858802005937538802755768586283562577318130132229704440242756802832461866576134525866443188189075099681477611991271518582752202087647050287290435099567090298880 1 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 1763828727970354025029815333203658880372464752873512769223263433198391316759066761943245906796388758169024137426284358753103840229676711874105598209013626475328457299026637849470352007032680958971182964496708227390616484100335533118705301754175092942799668145550199696946115722763070318767872331087742053119551658766261310256981679644940603158979138971271181610535288726872418122146976802342688752192628520630518766229152556699154472201527787138900068033489770476501970065716935297013476509086215034403407057270154634037728385547294796304977069313477749888246737768105837977833189321665280440353723809821706908586408555653671174957708360607922871575997616644655935345678870365291695435007004673 4 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 32392277436537337121108821321158945201013400233146666442174251338324225322952168268895022270527175811884020448160809835559743419953623578911283780200519920832334667064738865326183723684481194215986547306943033412315286985680420354873810308993886229302848273608932154282810322058835808140658571160426199198419986708592763645074885572417640444993542018229920262634939641955770172034546373737221263105317340833055648480914161799058255541211933486782705376322525993499010957292679800663422967444758788774123473648908455714005933796163531728935085133947183218421806250980540490820059974324919307990670618110122657656356699516125980440145133022248192917432041223881449447775057870874285909456608331744367885328217939426999248483104145579660241158776328434633902536812380081556601422910920931368126065509303879084295635088078836884520185327679010214479752712628623759804575634154482563263412078147843420052878881923672356804986806396597437816772256477209834359241326295832602010993070351272315665276538124186103697710083358758551226493474592649310 6 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 7281391701688604079351991900860344067299189831684958645573789530411930124931362409435034141274816961589220774127945180946447742431988194411770829386108497946504670911751712435212175675013649487106481699185405927888113570025199057892117544632146123258175916438809939643218084145129879056299610987148522923362258322790880256435699531294108072000545100887456755716046269307380918799504490710404199762552991214947516991901108251568139641824692570528335240349726030426993021767095501456163136622733694307414643525414497118420824852567240999554756105353746248968859157414090878357755687790870640814042839380067978003104144923570401832971215351222842296740657923731011419587470518588056026881098996977878589851837993494084723505809710847948928429572160729793927369748076757749402013831043703569386698208138410001686533586707263823868040805940775984302965535679725896798969176885098180060593334560868675992176727736464370388464015682849806233210428401607463582534581500065620462049858607950176542928555034130736703949752635020055938183166148247569834020135203266362546423646723814176147682049466457365917844696228636410952808000018297713141211347928564298183566962053492547502280590476256176521336942854721925203000797539168149250552459881233376821826055661047518072299872250388293473595419327701986862707668405055100118972981603870454587836464226890032626076722071993640293998078966957739212802 8 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 855041548878205429171920504191716285825710874599539580179793981339341438643436481334758231622574598787372885137546742907242316929188640972007112021559994148859700229961199971550467321611811256340837836798359633948968538495356897061586511795456561450502757404681182916291224611795333450383864466714495822716455402883403005773698982047985333540218376548732801970622848996979338472410262387244634841289129730600819102573732155600441727134180738141836880362189289073040058359491724295457921806028165841040524244317882189085276936402421610938504646861007024251312355299221147169176625044899561423564723553849458418399784857965731538168986972421675542391116023473520023933474127537490618254838403468523251587790358475641703247869711261937155415496031489023701507316890638910721484659318261013310264748163625066445570187141257747321671315777368116480361006269335662374174736 5 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 537174127805776340859667260388470155060123773839854813697399207570458360266698545465556183475999859003564941381039576646901262304303053862390736853679170770758454599730849569438277569377957140821921819230270306196248570154225458670871843287142246109016810527312543602412575650203283477521943498365602743294433781075014238331856077444181779954341280297081421916070030425660125599294511185368159249101109903058977805483476732945766231063667500858103318741992106785173432878798008721166266636697059118011022312853669756092310398764088595911716871986182730675608718117354847847947212076354288900861016646570224552266240398136643115456257270963298605240503205726123851228130240174388130371307621920956279245015970008570734497786674641276550788987413895349532014800503896226899645563349044631031824668139514270575359760570640138762563648253461582346480021283745638646240 5 (Nat.add i (Nat.mul 12 s))

noncomputable def pieceOK : Bool :=
  allR 48 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 30 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 48) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (14 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

theorem div_nat (s : Fin 48) (i : Fin 12) (r : ℕ) :
    ((14 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (14 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 48) (i : Fin 12) (r : ℕ) (hr : r < 80) :
    inner s i ((14 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (80 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 80 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((14 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (14 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((14 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((14 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 1206204443814160987705424022307511782363880200860227446558329378534900551029067604718849178505360 8 k

def tblV (k : ℕ) : ℕ := ctabN 1206073048996538942048225262199928145949825315745302523699415238975484112337201017288195790604292 8 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

def dv (t : ℕ) : ℕ := dtabV (t % 40)

def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 40) + tblV ((n - 1) % 40)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 40) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 40 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 40 - 1 = n - 1 + 40 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 40)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 80) = b n + 2 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 80 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 80 - 1 = n - 1 + 40 * 2 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 40)]
  ring

theorem b_res (k j : ℕ) (hj : j < 40) : b (40 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (40 * k + (1 + j) < 1) by omega),
    show 40 * k + (1 + j) - 1 = j + 40 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 40), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

noncomputable def periodR (r : ℕ) : Bool :=
  (allR 48 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 48 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 14 r)) &&
    Nat.beq (sumR 48 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 2 (dv (Nat.add 13 r)))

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

theorem period_facts (r : ℕ) (hr : r < 80) :
    (∀ s, s < 48 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 48 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (14 + r) ∧
    (sumR 48 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 2 * dv (13 + r) := by
  have h : periodR r = true := by
    rcases (show r < 2 ∨ (2 ≤ r ∧ r < 4) ∨ (4 ≤ r ∧ r < 6) ∨ (6 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 10) ∨ (10 ≤ r ∧ r < 12) ∨ (12 ≤ r ∧ r < 14) ∨ (14 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 18) ∨ (18 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 22) ∨ (22 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 26) ∨ (26 ≤ r ∧ r < 28) ∨ (28 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 34) ∨ (34 ≤ r ∧ r < 36) ∨ (36 ≤ r ∧ r < 38) ∨ (38 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 42) ∨ (42 ≤ r ∧ r < 44) ∨ (44 ≤ r ∧ r < 46) ∨ (46 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 50) ∨ (50 ≤ r ∧ r < 52) ∨ (52 ≤ r ∧ r < 54) ∨ (54 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 58) ∨ (58 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 62) ∨ (62 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 66) ∨ (66 ≤ r ∧ r < 68) ∨ (68 ≤ r ∧ r < 70) ∨ (70 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 74) ∨ (74 ≤ r ∧ r < 76) ∨ (76 ≤ r ∧ r < 78) ∨ 78 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 48) (hi : i < 12) (hr : r < 80) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 48 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 48 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 48]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 80) : S ((14 : ℤ) + r) = b (14 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 80) : Gs ((14 : ℤ) + r) = ((2 * dv (13 + r) : ℕ) : ℤ) := by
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

theorem inner_nonneg (s : Fin 48) (i : Fin 12) (n : ℤ) (hn : 14 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 14 + t := ⟨(n - 14).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 80
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 80) (by omega) (by omega)
      have e : (14 : ℤ) + t = (14 + (t - 80 : ℕ)) + 80 := by
        push_cast [Nat.cast_sub (by omega : 80 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 14 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem grow (n : ℕ) (hn : 14 ≤ n) : (2 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 14) % 80 < 80 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((14 : ℤ) + (((n - 14) % 80 : ℕ) : ℤ)) + 80 * (((n - 14) / 80 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (13 + (n - 14) % 80) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 14 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 94
    · obtain ⟨r, rfl⟩ : ∃ r, n = 14 + r := ⟨n - 14, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 80) (by omega) (by omega)
      have h2 := S_shift ((n - 80 : ℕ) : ℤ)
      have h3 := b_shift (n - 80) (by omega)
      have h4 := grow (n - 80) (by omega)
      rw [show n - 80 + 80 = n by omega] at h3
      rw [show ((n - 80 : ℕ) : ℤ) + 80 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

theorem small_box (x y : ℤ) (s : Fin 48) (h : F (x, y, s) ≤ 13) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 96) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 3) (Nat.mul (BW i) 3)) 16) (Nat.add (Nat.mul 16 a) (Nat.mul 16 b))

theorem pot_box (a b : ℕ) (s : Fin 48) (i : Fin 12) :
    pot ((a : ℤ) - 3, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 48) : F ((a : ℤ) - 3, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 3, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 3, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 3, (b : ℤ) - 3, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨k, hk⟩
      omega
    omega

noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 7 fun a => sumR 7 fun b => sumR 48 fun s => cond (Nat.beq (FN a b s) f) 1 0

noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

def smallK0 : PLift (allI 0 12 smallR = true) :=
  ⟨by decide +kernel⟩

def smallK1 : PLift (allI 12 2 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 14) : cntB n = b n := by
  have h : smallR n = true := by
    rcases (show n < 12 ∨ 12 ≤ n by omega) with h | h
    · exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
    · exact allI_get _ _ _ smallK1.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

def ib (q : ℕ × ℕ × Fin 48) : V := ((q.1 : ℤ) - 3, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 13) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 7 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 48 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 3).toNat, (y + 3).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 3).toNat (y + 3).toNat s
        rw [show (((x + 3).toNat : ℕ) : ℤ) - 3 = x by omega,
          show (((y + 3).toNat : ℕ) : ℤ) - 3 = y by omega, h] at e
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 48]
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

theorem a_eq_S (n : ℕ) (hn : 14 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 14 ∨ 14 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1


def drec_baseK : PLift (∀ t : ℕ, t < 40 → dv (t + 10) + dv (t + 6) + dv (t + 4) + dv (t + 0) = dv (t + 9) + 2 * dv (t + 5) + dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 40 → dv (t + 10) + dv (t + 6) + dv (t + 4) + dv (t + 0) = dv (t + 9) + 2 * dv (t + 5) + dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 10) : ℤ) = (dv (t + 9) : ℤ) - (dv (t + 6) : ℤ) + 2 * (dv (t + 5) : ℤ) - (dv (t + 4) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 40 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 4, e 5, e 6, e 9, e 10]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 40) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

def recur_baseK : PLift (∀ q : ℕ, q < 40 → b (q + 11) + b (q + 7) + b (q + 5) + b (q + 1) = b (q + 10) + 2 * b (q + 6) + b (q + 2)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 40 → b (q + 11) + b (q + 7) + b (q + 5) + b (q + 1) = b (q + 10) + 2 * b (q + 6) + b (q + 2) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 11) : ℤ) = b (q + 10) - b (q + 7) + 2 * b (q + 6) - b (q + 5) + b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 40 ∨ 40 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 40 := ⟨q - 40, by omega⟩
      have h0 : (b (v + 11) : ℤ) = b (v + 10) - b (v + 7) + 2 * b (v + 6) - b (v + 5) + b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 41) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 40 = v + 41 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s2 : (b (v + 42) : ℤ) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 40 = v + 42 from Nat.add_assoc _ _ _,
          show v + 2 - 1 = v + 1 from Nat.add_sub_assoc (by decide : 1 ≤ 2) v] at h
        exact_mod_cast h
      have s5 : (b (v + 45) : ℤ) = b (v + 5) + dv (v + 4) := by
        have h := b_step (v + 5) (le_trans (by decide : 1 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 40 = v + 45 from Nat.add_assoc _ _ _,
          show v + 5 - 1 = v + 4 from Nat.add_sub_assoc (by decide : 1 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 46) : ℤ) = b (v + 6) + dv (v + 5) := by
        have h := b_step (v + 6) (le_trans (by decide : 1 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 40 = v + 46 from Nat.add_assoc _ _ _,
          show v + 6 - 1 = v + 5 from Nat.add_sub_assoc (by decide : 1 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 47) : ℤ) = b (v + 7) + dv (v + 6) := by
        have h := b_step (v + 7) (le_trans (by decide : 1 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 40 = v + 47 from Nat.add_assoc _ _ _,
          show v + 7 - 1 = v + 6 from Nat.add_sub_assoc (by decide : 1 ≤ 7) v] at h
        exact_mod_cast h
      have s10 : (b (v + 50) : ℤ) = b (v + 10) + dv (v + 9) := by
        have h := b_step (v + 10) (le_trans (by decide : 1 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 40 = v + 50 from Nat.add_assoc _ _ _,
          show v + 10 - 1 = v + 9 from Nat.add_sub_assoc (by decide : 1 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 51) : ℤ) = b (v + 11) + dv (v + 10) := by
        have h := b_step (v + 11) (le_trans (by decide : 1 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 40 = v + 51 from Nat.add_assoc _ _ _,
          show v + 11 - 1 = v + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) v] at h
        exact_mod_cast h
      show (b (v + 51) : ℤ) = b (v + 50) - b (v + 47) + 2 * b (v + 46) - b (v + 45) + b (v + 42) - b (v + 41)
      linear_combination s11 - (1) * s10 - (-1) * s7 - (2) * s6 - (-1) * s5 - (1) * s2 - (-1) * s1 + h0 + hd

theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) - a (n - 4) + 2 * a (n - 5) - a (n - 6) + a (n - 9) - a (n - 10) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
  rw [show q + 11 - 1 = q + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) q, show q + 11 - 4 = q + 7 from Nat.add_sub_assoc (by decide : 4 ≤ 11) q, show q + 11 - 5 = q + 6 from Nat.add_sub_assoc (by decide : 5 ≤ 11) q, show q + 11 - 6 = q + 5 from Nat.add_sub_assoc (by decide : 6 ≤ 11) q, show q + 11 - 9 = q + 2 from Nat.add_sub_assoc (by decide : 9 ≤ 11) q, show q + 11 - 10 = q + 1 from Nat.add_sub_assoc (by decide : 10 ≤ 11) q]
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

def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (b n) (bk n 4)) (bk n 6)) (bk n 10)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 1) (Nat.mul 2 (bk n 5))) (bk n 9)) (ind n 0)) (Nat.mul 3 (ind n 1))) (Nat.mul 4 (ind n 2))) (Nat.mul 4 (ind n 3))) (Nat.mul 4 (ind n 4))) (Nat.mul 4 (ind n 5))) (Nat.mul 4 (ind n 6))) (Nat.mul 4 (ind n 7))) (Nat.mul 4 (ind n 8))) (Nat.mul 3 (ind n 9))) (ind n 10)

def gfK : PLift ((allR 11 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

theorem gf_low (n : ℕ) (hn : n < 11) :
    1 * (b (n) : ℚ) - 1 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 1 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 2 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 1 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 3 + (if n = 2 then (1 : ℚ) else 0) * 4 + (if n = 3 then (1 : ℚ) else 0) * 4 + (if n = 4 then (1 : ℚ) else 0) * 4 + (if n = 5 then (1 : ℚ) else 0) * 4 + (if n = 6 then (1 : ℚ) else 0) * 4 + (if n = 7 then (1 : ℚ) else 0) * 4 + (if n = 8 then (1 : ℚ) else 0) * 4 + (if n = 9 then (1 : ℚ) else 0) * 3 + (if n = 10 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

theorem gf_high (q : ℕ) :
    1 * (b (q + 11) : ℚ) - 1 * (if 1 ≤ q + 11 then (b (q + 11 - 1) : ℚ) else 0) + 1 * (if 4 ≤ q + 11 then (b (q + 11 - 4) : ℚ) else 0) - 2 * (if 5 ≤ q + 11 then (b (q + 11 - 5) : ℚ) else 0) + 1 * (if 6 ≤ q + 11 then (b (q + 11 - 6) : ℚ) else 0) - 1 * (if 9 ≤ q + 11 then (b (q + 11 - 9) : ℚ) else 0) + 1 * (if 10 ≤ q + 11 then (b (q + 11 - 10) : ℚ) else 0) =
      (if q + 11 = 0 then (1 : ℚ) else 0) * 1 + (if q + 11 = 1 then (1 : ℚ) else 0) * 3 + (if q + 11 = 2 then (1 : ℚ) else 0) * 4 + (if q + 11 = 3 then (1 : ℚ) else 0) * 4 + (if q + 11 = 4 then (1 : ℚ) else 0) * 4 + (if q + 11 = 5 then (1 : ℚ) else 0) * 4 + (if q + 11 = 6 then (1 : ℚ) else 0) * 4 + (if q + 11 = 7 then (1 : ℚ) else 0) * 4 + (if q + 11 = 8 then (1 : ℚ) else 0) * 4 + (if q + 11 = 9 then (1 : ℚ) else 0) * 3 + (if q + 11 = 10 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 11) : ℤ) = b (q + 10) - b (q + 7) + 2 * b (q + 6) - b (q + 5) + b (q + 2) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 11 - 1 = q + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) q, show q + 11 - 4 = q + 7 from Nat.add_sub_assoc (by decide : 4 ≤ 11) q, show q + 11 - 5 = q + 6 from Nat.add_sub_assoc (by decide : 5 ≤ 11) q, show q + 11 - 6 = q + 5 from Nat.add_sub_assoc (by decide : 6 ≤ 11) q, show q + 11 - 9 = q + 2 from Nat.add_sub_assoc (by decide : 9 ≤ 11) q, show q + 11 - 10 = q + 1 from Nat.add_sub_assoc (by decide : 10 ≤ 11) q, show 1 ≤ q + 11 from le_trans (by decide : 1 ≤ 11) (Nat.le_add_left 11 q), show 4 ≤ q + 11 from le_trans (by decide : 4 ≤ 11) (Nat.le_add_left 11 q), show 5 ≤ q + 11 from le_trans (by decide : 5 ≤ 11) (Nat.le_add_left 11 q), show 6 ≤ q + 11 from le_trans (by decide : 6 ≤ 11) (Nat.le_add_left 11 q), show 9 ≤ q + 11 from le_trans (by decide : 9 ≤ 11) (Nat.le_add_left 11 q), show 10 ≤ q + 11 from le_trans (by decide : 10 ≤ 11) (Nat.le_add_left 11 q), show ¬ q + 11 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 11) (Nat.le_add_left 11 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) + C 1 * (A * X ^ 4) - C 2 * (A * X ^ 5) + C 1 * (A * X ^ 6) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 10) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf_num : ((X + 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 6 + X ^ 3 + 1) : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 3 + X ^ 2 * C 4 + X ^ 3 * C 4 + X ^ 4 * C 4 + X ^ 5 * C 4 + X ^ 6 * C 4 + X ^ 7 * C 4 + X ^ 8 * C 4 + X ^ 9 * C 3 + X ^ 10 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1) =
      (X + 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 6 + X ^ 3 + 1) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
    linarith [gf_high q]

end Count
end OMA.S_oeis_a311088
theorem OMA.solution : type_of% @OMA.S_oeis_a311088.main :=
  ⟨OMA.S_oeis_a311088.Count.gf, OMA.S_oeis_a311088.Count.recur⟩
