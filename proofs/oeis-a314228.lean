import OMAStatements.S_oeis_a314228

namespace OMA.S_oeis_a314228

abbrev V := ℤ × ℤ × Fin 16

def tget (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 1145324612
  | 1 => 1736843522
  | 2 => 878072882
  | 3 => 1163215667
  | 4 => 1735729427
  | 5 => 1451700737
  | 6 => 592930097
  | 7 => 1164329762
  | 8 => 307787312
  | 9 => 1450586642
  | 10 => 880301072
  | 11 => 1166557952
  | 12 => 879186977
  | 13 => 1449472547
  | 14 => 594044192
  | 15 => 1165443857
  | _ => 0

def Ac (i : Fin 8) : ℤ := tget 22578992 4 4 i.val
def Bc (i : Fin 8) : ℤ := tget 2021986307 4 4 i.val
def Cc (s : Fin 16) (i : Fin 8) : ℤ := tget (CcT s.val) 4 4 i.val

def pot (v : V) (i : Fin 8) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

def F (v : V) : ℤ := max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 8) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i := max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩

theorem cls (P : Fin 16 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

def dl (e : Fin 16 × Fin 16 × ℤ × ℤ) (j : Fin 8) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 8, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by decide +kernel

theorem adj_of_mem (e : Fin 16 × Fin 16 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem shift (x y : ℤ) (e : Fin 16 × Fin 16 × ℤ × ℤ) (j : Fin 8) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]; ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u; obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    apply F_le_all; intro j
    have hs := (E_step e he j).1; have hu := le_F (x, y, e.1) j
    rw [shift x y e j]; omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w; obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    apply F_le_all; intro j
    have hs := (E_step e he j).2; have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu; omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h; have hl := lip w v hadj.symm; omega

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega
theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega
theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

theorem farkas (x y : ℤ) (s : Fin 16) (a1 b1 a2 b2 a3 b3 i0 : Fin 8) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

def fd (i j : Fin 8) (f : ℕ) : ℤ := tget 478366894330600698974672350257859590181377927292049889181037924932362126210319924553143304310132886687401191773944039950263227811100558904035408401261412236097038432425943793054042447296675026410630439029270209456332937085516017489116483578238520529129702906806617792035453657086903275189440007655660420383979032894042480978817827215388573677983959817774246959819166860515068793529651417947233613745131530904944858610579270221535760986254984271090309495390209879074633636982721339396798357457047493684925055661478376457592857196786662931409585140483765743886075758041092530704279036692119172415795039809740295848678885534068171158507828936519706154385344994688085292260876940790334998313618598464714649287398051494321955638315816200350475671174826437418965414213862419409125888753664 7 0 ((i.val * 8 + j.val) * 6 + f)
def fk1 (i j : Fin 8) : Fin 8 := ⟨(fd i j 0).toNat % 8, Nat.mod_lt _ (by norm_num)⟩
def fk2 (i j : Fin 8) : Fin 8 := ⟨(fd i j 1).toNat % 8, Nat.mod_lt _ (by norm_num)⟩
def fm1 (i j : Fin 8) : ℤ := fd i j 2
def fm2 (i j : Fin 8) : ℤ := fd i j 3
def fm0 (i j : Fin 8) : ℤ := fd i j 4
def fmj (i j : Fin 8) : ℤ := fd i j 5

def srcv (p : ℕ) : ℕ := (tget 139984045829865608743478401418567896718143717989085819471648743518783117113724977358855033273306841088 4 0 p).toNat
def dlv (p : ℕ) (j : Fin 8) : ℤ := tget 2492203611525343733669538662398866458549888926270277486649987380813773088915020306217934397895470710305580850820154200610541454551107617144918944799367551490144384324388625417449523428001776749693398184843922864307561487921648069881046570316028362803776518539452703428072862723157077681396156390323689859898943830748997954859933065097974836968002643685295515845324258026547824422310251159604540137801380 2 1 (p * 8 + j.val)

def nxt (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩
def prv (i : Fin 8) : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by norm_num)⟩
def nonadj (i j : Fin 8) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i
instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

def farXY (i j : Fin 8) : Bool :=
  decide (0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0)

def farC (s : Fin 16) (i j : Fin 8) : Bool :=
  decide (0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
    fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (8 - Cc s i))

def dlOK : Bool :=
  (List.range 84).all fun p => decide (srcv p = (E.getD p (0, 0, 0, 0)).1.val) &&
    (List.finRange 8).all fun j => decide (dlv p j = dl (E.getD p (0, 0, 0, 0)) j)

theorem far (s : Fin 16) (i j : Fin 8) (hxy : farXY i j = true) (hc0 : farC s i j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 7 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 8 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0
theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl; have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl; have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl; split_ifs <;> omega
theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl; have e1 : (1 : Fin 3).val = 1 := rfl; have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *; split_ifs at * <;> omega

def ruleT : ℕ := 2044402165331413879392628134627533072175718664105185611013301354202329087616498164923898767666398626975665781879244996353643982248489438808077263726888183502460228211616618678030701203521036626968923219566721371469382704377547211167272425218919604098831225371802017868611525666144340506064093525308437827458538513176285005868671220849623259115440387771677813666420482652400388020464116435250124715328404509028015649988722718375958905881366584732398928618829704371251350959187888168448053180632790596839337649166601208525343852509738196278960369112389294292126296559426928183312192672158441250761929862599474357449149560896909252772011854411053904004228502598504560619894858551406519224001150098478066746652183747581576514107540078905931900355093680676627923871856133146469384682800182352045025982310757666222493071826669260435920754806725748063249129240581701958383943562764377517632311821447053506226665805814010731150653671452781593665242108016271460904793296137736022823707804415064333721462427448735566682961628559293488259906342815427801324918091761306708373277880272941855476965139066659355322874711136290368859842378137496113687337759432838697546268859949056251962950961558330853216678697036583612789095848929809558332595645074116825349992770674791127194621251380905774995593980565321365302493106248886203728395926442752848198188281576989012376920024039379882254477073351603889750525693536305679732231897242977465418019369229672452112417902839723927177835844554443763112975505925200201255145639540155295747555886060954590726414879990170449319540046107167969315146670528127101971036999769618899318486619170079111292722943019213478385574733778753246615692955460454848678941837064948172767512931661321077316937419254346754142640604213667048013327664713936401554428887877979119835714483327487660337967362791586162252249303660179302495150220352928166605500232784638743748730222411324748917386637204824213267140325612523892752699420902661353334046615879551171865533041015169432171965005346142403779180191336044982631997286614295670562780685582184364644930005645049148724856977980833133376053511961431439467633823597034146488541779886293344207047579541572780520702240082801444836947098287489872129698924988266812891597105224364810384092589789171749145746949378623186564401619359797507093332441715876889785264652359025256680623236858418955100574570358684098048430879316113378985743074990740768912198983878559854908680337902026966
def ruleV : ℕ := 4728825271890454123922291298260324734290020657752049915237117805237162470097663549385600847883218413004900383780918707352463576717130845246606198847772845054112903101091476089679415982183857119491324153449652693975201489616683572155616820505279687750262952637078049506160553463890294898388027801610353308774858923872182603309242608963618602715389950777032735213241245105521976939892918461463623963695664806775094966453858557496420412150904247847330663626642183173949565658114820359767624841685673547899596562818657428514486616664370457276298154023086815499559863631981439783665116451178377880459266487502654015579317626753997494018424447060231401638990404707309845363689201103209209746849486426985113412464363271403983087834306739652724853624985127821263325073614142420435692979274371998084027878717101196052109037636311205464669772484054264671887784751233761775081541880449214189696195363887121408178152708999930144642335509809743930385305123569943952544104876387204870779533330003394926563515305931615419405149115412876618974152242054710413189421823956622069093895499151265859887006289256837735118029921667371499579960849677557257863490743860781662933941747712
def ruleW (s k : ℕ) : ℕ := ruleV >>> (42 * (ruleT >>> (7 * (s * 72 + k)) % 2 ^ 7)) % 2 ^ 42

def rd (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 7 0 f
def rk (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat
def re (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat
def r1 (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2
def r2 (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3
def r0 (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4
def rg (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 84 ∧ srcv (re s i c1 c2) = s.val ∧ dlv (re s i c1 c2) i ≤ -1 ∧
      dlv (re s i c1 c2) (nxt i) ≤ (c1.val : ℤ) - 1 ∧ dlv (re s i c1 c2) (prv i) ≤ (c2.val : ℤ) - 1)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 7)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

theorem tables_ok : (∀ i j, nonadj i j → farXY i j = true) ∧ (∀ s i j, nonadj i j → farC s i j = true) ∧
    dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by decide +kernel

theorem edge_at (p : ℕ) (hp : p < 84) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1; unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, forall_const] at h
  exact h p hp

theorem point_contra (x y : ℤ) (s : Fin 16) (i : Fin 8) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 7)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 7 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) : False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

theorem far_step (s : Fin 16) (i : Fin 8) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 7 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := le_F (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := le_F (x, y, s) (prv i); omega
  have hv := tables_ok.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i))) (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := scl_le _ p1; have q2 := scl_le _ p2
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2 k3
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hmem : E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i))) (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp; rw [hs0] at hsrc
    generalize E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i))) (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := adj_of_mem e hmem x y; rw [hs] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j; rw [hs] at hsh; rw [hsh]
    have hst := (E_step e hmem j).1; have hj := le_F (x, y, s) j
    by_cases hji : j = i
    · subst hji; omega
    by_cases hjn : j = nxt i
    · subst hjn; omega
    by_cases hjp : j = prv i
    · subst hjp; omega
    have hna : nonadj i j := ⟨hji, hjn, hjp⟩
    have := far s i j (tables_ok.1 i j hna) (tables_ok.2.1 s i j hna) x y h hF
    omega
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (point_contra x y s i _ _ _ _ _ hu0 ha hb hc (scl_eq _ p1 hc1) (scl_eq _ p2 hc2) (h ▸ hF)).elim
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := scl_eq _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 ha hb hc
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := scl_eq _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 ha hb hc
    simp only [pot] at e2
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem far_desc (v : V) (hF : 7 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨i, hi⟩ := exists_F (x, y, s); exact far_step s i x y hi hF

theorem Cbound : ∀ s : Fin 16, ∀ j : Fin 8, -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by decide +kernel

theorem box_pairs : 1 * Ac 1 + 4 * Ac 4 = 15 ∧ 1 * Bc 1 + 4 * Bc 4 = 0 ∧
    4 * Ac 0 + 1 * Ac 5 = (-15) ∧ 4 * Bc 0 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 4 * Ac 5 = 0 ∧ 1 * Bc 0 + 4 * Bc 5 = 15 ∧
    3 * Ac 0 + 4 * Ac 2 = 0 ∧ 3 * Bc 0 + 4 * Bc 2 = (-19) := by
  decide +kernel

theorem coord_le (x y : ℤ) (s : Fin 16) :
    15 * x ≤ 5 * F (x, y, s) + 20 ∧
    15 * (-x) ≤ 5 * F (x, y, s) + 20 ∧
    15 * y ≤ 5 * F (x, y, s) + 20 ∧
    19 * (-y) ≤ 7 * F (x, y, s) + 28 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 1 + 4 * pot (x, y, s) 4 = 15 * x + 1 * Cc s 1 + 4 * Cc s 4 := by simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 1; have r0 := le_F (x, y, s) 4; have k0 := Cbound s 1; have l0 := Cbound s 4
  have e1 : 4 * pot (x, y, s) 0 + 1 * pot (x, y, s) 5 = 15 * (-x) + 4 * Cc s 0 + 1 * Cc s 5 := by simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0; have r1 := le_F (x, y, s) 5; have k1 := Cbound s 0; have l1 := Cbound s 5
  have e2 : 1 * pot (x, y, s) 0 + 4 * pot (x, y, s) 5 = 15 * y + 1 * Cc s 0 + 4 * Cc s 5 := by simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 0; have r2 := le_F (x, y, s) 5; have k2 := Cbound s 0; have l2 := Cbound s 5
  have e3 : 3 * pot (x, y, s) 0 + 4 * pot (x, y, s) 2 = 19 * (-y) + 3 * Cc s 0 + 4 * Cc s 2 := by simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 0; have r3 := le_F (x, y, s) 2; have k3 := Cbound s 0; have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem farkas_ub (x y : ℤ) (s : Fin 16) (a1 a2 a3 : Fin 8) (t l1 l2 l3 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t))
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t) : False := by
  obtain ⟨hl1, hl2, hl3, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, hx', hy', hk]

theorem F_nonneg0 (x y : ℤ) : 0 ≤ F (x, y, 0) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 0) k).trans (show F (x, y, 0) ≤ -1 by omega)
  exact farkas_ub x y 0 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg1 (x y : ℤ) : 0 ≤ F (x, y, 1) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 1) k).trans (show F (x, y, 1) ≤ -1 by omega)
  exact farkas_ub x y 1 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg2 (x y : ℤ) : 0 ≤ F (x, y, 2) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 2) k).trans (show F (x, y, 2) ≤ -1 by omega)
  exact farkas_ub x y 2 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg3 (x y : ℤ) : 0 ≤ F (x, y, 3) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 3) k).trans (show F (x, y, 3) ≤ -1 by omega)
  exact farkas_ub x y 3 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg4 (x y : ℤ) : 0 ≤ F (x, y, 4) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 4) k).trans (show F (x, y, 4) ≤ -1 by omega)
  exact farkas_ub x y 4 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg5 (x y : ℤ) : 0 ≤ F (x, y, 5) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 5) k).trans (show F (x, y, 5) ≤ -1 by omega)
  exact farkas_ub x y 5 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg6 (x y : ℤ) : 0 ≤ F (x, y, 6) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 6) k).trans (show F (x, y, 6) ≤ -1 by omega)
  exact farkas_ub x y 6 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg7 (x y : ℤ) : 0 ≤ F (x, y, 7) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 7) k).trans (show F (x, y, 7) ≤ -1 by omega)
  exact farkas_ub x y 7 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg8 (x y : ℤ) : 0 ≤ F (x, y, 8) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 8) k).trans (show F (x, y, 8) ≤ -1 by omega)
  exact farkas_ub x y 8 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg9 (x y : ℤ) : 0 ≤ F (x, y, 9) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 9) k).trans (show F (x, y, 9) ≤ -1 by omega)
  exact farkas_ub x y 9 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg10 (x y : ℤ) : 0 ≤ F (x, y, 10) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 10) k).trans (show F (x, y, 10) ≤ -1 by omega)
  exact farkas_ub x y 10 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg11 (x y : ℤ) : 0 ≤ F (x, y, 11) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 11) k).trans (show F (x, y, 11) ≤ -1 by omega)
  exact farkas_ub x y 11 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg12 (x y : ℤ) : 0 ≤ F (x, y, 12) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 12) k).trans (show F (x, y, 12) ≤ -1 by omega)
  exact farkas_ub x y 12 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg13 (x y : ℤ) : 0 ≤ F (x, y, 13) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 13) k).trans (show F (x, y, 13) ≤ -1 by omega)
  exact farkas_ub x y 13 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg14 (x y : ℤ) : 0 ≤ F (x, y, 14) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 14) k).trans (show F (x, y, 14) ≤ -1 by omega)
  exact farkas_ub x y 14 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg15 (x y : ℤ) : 0 ≤ F (x, y, 15) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 15) k).trans (show F (x, y, 15) ≤ -1 by omega)
  exact farkas_ub x y 15 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)

theorem F_nonneg (v : V) : 0 ≤ F v :=
  cls (fun s => 0 ≤ F (v.1, v.2.1, s)) (F_nonneg0 v.1 v.2.1) (F_nonneg1 v.1 v.2.1) (F_nonneg2 v.1 v.2.1) (F_nonneg3 v.1 v.2.1) (F_nonneg4 v.1 v.2.1) (F_nonneg5 v.1 v.2.1) (F_nonneg6 v.1 v.2.1) (F_nonneg7 v.1 v.2.1) (F_nonneg8 v.1 v.2.1) (F_nonneg9 v.1 v.2.1) (F_nonneg10 v.1 v.2.1) (F_nonneg11 v.1 v.2.1) (F_nonneg12 v.1 v.2.1) (F_nonneg13 v.1 v.2.1) (F_nonneg14 v.1 v.2.1) (F_nonneg15 v.1 v.2.1) v.2.2

theorem near_box (x y : ℤ) (s : Fin 16) (hF : F (x, y, s) ≤ 7) :
    (-3) ≤ x ∧ x ≤ 3 ∧ (-4) ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; omega

def hint (a b s : ℕ) : ℕ := 49492631956723857035512474747424538198911292015206358565772654863677031435068496671601318212234850920132418472033653543930203128176056825914419014899524072821924152476609351382968754014774533476710640557656226806510862312076467478213502014143179782227126812282443300361207828672875325922424404395648756616660119999990843436105888173220084549666762657765837128479546307969984483310114135209424656397823798986914015506532066945693764403824787054702909025538733027792644791960613359567340630475919275717552817681824573697204527906771213826887226015542898932888851543025058985698177469430200432836356872195210147524420806641802999653066459670972980397244554672596748397536941616384276720779399116159286319210768064559861522181318291072153586393665320287597576252802964188490091247676862261920508840628579721839166529639191098275997338071911965634656302922357741723284685971210231868482637354131967127750069544011784129875040720303720077929386519480710721969042386212069215635686979222958576455107696406674546889403855306088914872462466419338353256848396218924238430731296515320198221532096952810434184507297136875176688535313619748542948465655677513177982936672541623371554444945337755657249876285102248377574046733230689776569924439946701459123149713165219048795441456138705436672 >>> (7 * ((a * 8 + b) * 16 + s)) % 2 ^ 7

def nearOK : Bool :=
  (List.range 7).all fun a => (List.range 8).all fun b => (List.finRange 16).all fun s =>
    decide (7 < F ((a : ℤ) + (-3), (b : ℤ) + (-4), s)) ||
      decide (((a : ℤ) + (-3), (b : ℤ) + (-4), s) = v0) ||
      decide (hint a b s.val < 84 ∧ (E.getD (hint a b s.val) (0, 0, 0, 0)).1 = s ∧
        F ((a : ℤ) + (-3) + (E.getD (hint a b s.val) (0, 0, 0, 0)).2.2.1,
          (b : ℤ) + (-4) + (E.getD (hint a b s.val) (0, 0, 0, 0)).2.2.2,
          (E.getD (hint a b s.val) (0, 0, 0, 0)).2.1) + 1 = F ((a : ℤ) + (-3), (b : ℤ) + (-4), s))

theorem nearOK_eq : nearOK = true := by decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 7) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq; unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x - (-3)).toNat (by omega) (y - (-4)).toNat (by omega) s
  have ex : (((x - (-3)).toNat : ℕ) : ℤ) + (-3) = x := by omega
  have ey : (((y - (-4)).toNat : ℕ) : ℤ) + (-4) = y := by omega
  rw [ex, ey] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with (h1 | h1) | ⟨hlen, hs, hfe⟩
  · omega
  · exact absurd h1 hv
  · have he : E.getD (hint (x - (-3)).toNat (y - (-4)).toNat s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
    generalize E.getD (hint (x - (-3)).toNat (y - (-4)).toNat s.val) (0, 0, 0, 0) = e at he hs hfe
    subst hs; exact ⟨_, adj_of_mem e he x y, hfe⟩

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 7
  · exact near_desc v hF hv
  · exact far_desc v (by omega)

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n; induction n with
    | zero =>
      intro v hv; by_cases hv0 : v = w0
      · subst hv0; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0; omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by rintro rfl; omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p; induction p with
    | nil => simp
    | cons h p ih => rw [SimpleGraph.Walk.length_cons]; have := hlip _ _ h; omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q; omega

theorem dist_eq (v : V) : G.dist v0 v = (F v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0; decide
  · intro u w h; have := lip u w h; have := F_nonneg w; have := F_nonneg u; show (F w).toNat ≤ (F u).toNat + 1; omega
  · intro v hv; obtain ⟨w, hw, he⟩ := desc v hv; refine ⟨w, hw, ?_⟩; have := F_nonneg w; show (F w).toNat + 1 = (F v).toNat; omega

namespace Count

def ctab (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

def gcN (k : ℕ) : ℤ := ctab 255 1 0 k
def gc (i : Fin 8) : ℤ := gcN i.val
def ApN (k : ℕ) : ℤ := ctab 22578992 4 4 k
def Ap (i : Fin 8) : ℤ := ApN i.val
def BpN (k : ℕ) : ℤ := ctab 2021986307 4 4 k
def Bp (i : Fin 8) : ℤ := BpN i.val
def alN (k : ℕ) : ℤ := ctab 10625 2 1 k
def al (i : Fin 8) : ℤ := alN i.val
def beN (k : ℕ) : ℤ := ctab 9860 2 1 k
def be (i : Fin 8) : ℤ := beN i.val

theorem prim : ∀ i : Fin 8, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by decide +kernel

def Dm (i j : Fin 8) : ℤ := Ac j * Bp i - Bc j * Ap i
def ka (i j : Fin 8) : ℤ := Ac j * al i + Bc j * be i
theorem orient : ∀ i : Fin 8, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

def par (s : Fin 16) (i : Fin 8) (c u : ℤ) : V := (al i * c + Bp i * u, be i * c - Ap i * u, s)
theorem pot_par (s : Fin 16) (i j : Fin 8) (c u : ℤ) : pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]; ring
theorem par_inv (v : V) (i : Fin 8) : v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v; have hb := (prim i).2.2.2; simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb
theorem pot_lev (v : V) (i : Fin 8) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i; simp only [pot]; rw [h1, h2]; ring
theorem par_inj (s : Fin 16) (i : Fin 8) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h; simp only [par, Prod.mk.injEq] at h; have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by rw [h3]; linear_combination (al i) * h2 + (be i) * h1
  linarith

theorem F_attained (v : V) : ∃ k : Fin 8, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by have h1 := le_F v k; have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩; omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7); omega
noncomputable def fi (v : V) : Fin 8 := Fin.find (fun k => pot v k = F v) (F_attained v)
theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj => lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩
theorem fi_iff (v : V) (i : Fin 8) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl; exact fi_spec v
  · rintro ⟨h1, h2⟩; obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))
theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by split_ifs <;> norm_num
theorem piece_iff (v : V) (i : Fin 8) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]; constructor
  · rintro ⟨rfl, h1, h2⟩; refine ⟨h1, fun j => ?_⟩; split_ifs with hj
    · have := h2 j hj; omega
    · have := le_F v j; omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩; have := h2 j; rw [if_pos hj] at this; omega

def cf1N (k : ℕ) : ℤ := ctab 359565072916727552481340600332891897384372943093205056462309442959627169648789584684357100544 5 0 k
def cf1 (i : Fin 8) (j : Fin 8) : ℤ := cf1N (j.val + 8 * i.val)
def cf2N (k : ℕ) : ℤ := ctab 162310368473858275262056523573422367043857133637465186708920809221100261584258591996961861599763251598253522944 6 0 k
def cf2 (i : Fin 8) (j : Fin 8) : ℤ := cf2N (j.val + 8 * i.val)
def cf3N (k : ℕ) : ℤ := ctab 69390640860608873503097766113068672916017136375711346209286810363560188137440122377200885760 5 0 k
def cf3 (i : Fin 8) (j : Fin 8) : ℤ := cf3N (j.val + 8 * i.val)
def cf0N (k : ℕ) : ℤ := ctab 1755204756524258686488141063130798321322229877766549341251357696 4 0 k
def cf0 (i : Fin 8) (j : Fin 8) : ℤ := cf0N (j.val + 8 * i.val)

def certG (i j : Fin 8) : Prop :=
  let h := i - 1; let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

def cTN (k : ℕ) : ℤ := ctab 3638222671496202877857194393362050541187945336794508323375690499286499478643515875481753333822576571242919598877854109903944958589264385169229392287908932 4 4 k
def cT (s : Fin 16) (i : Fin 8) : ℤ := cTN (i.val + 8 * s.val)
theorem cT_eq : ∀ s : Fin 16, ∀ i : Fin 8, cT s i = Cc s i := by decide +kernel

def certC (s : Fin 16) (i j : Fin 8) : Prop :=
  let h := i - 1; let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (4 - cT s i)
instance (i j : Fin 8) : Decidable (certG i j) := by unfold certG; infer_instance
theorem certG_ok : ∀ i j : Fin 8, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → certG i j := by decide +kernel

def certCN (s i j : ℕ) : Prop :=
  0 < cf1N (j + 8 * i) * (cTN ((i + 7) % 8 + 8 * s) - cTN (i + 8 * s) +
      (if (i + 7) % 8 < i then 1 else 0)) +
    cf2N (j + 8 * i) * (cTN ((i + 1) % 8 + 8 * s) - cTN (i + 8 * s) +
      (if (i + 1) % 8 < i then 1 else 0)) +
    cf3N (j + 8 * i) * (cTN (i + 8 * s) - cTN (j + 8 * s)) +
    cf0N (j + 8 * i) * (4 - cTN (i + 8 * s))
instance (s i j : ℕ) : Decidable (certCN s i j) := by unfold certCN; infer_instance
theorem certCN_ok : ∀ s, s < 16 → ∀ i, i < 8 → ∀ j, j < 8 →
    j = (i + 7) % 8 ∨ j = i ∨ j = (i + 1) % 8 ∨ certCN s i j := by decide +kernel
theorem fin_prev : ∀ i : Fin 8, (i - 1).val = (i.val + 7) % 8 := by decide +kernel
theorem fin_next : ∀ i : Fin 8, (i + 1).val = (i.val + 1) % 8 := by decide +kernel
theorem certC_ok (s : Fin 16) (i j : Fin 8) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certC s i j := by
  have a1 := fin_prev i; have a2 := fin_next i
  rcases certCN_ok s.val s.isLt i.val i.isLt j.val j.isLt with h | h | h | h
  · exact absurd (Fin.ext (h.trans a1.symm)) e1
  · exact absurd (Fin.ext h) e2
  · exact absurd (Fin.ext (h.trans a2.symm)) e3
  · show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
      cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
      cf3 i j * (cT s i - cT s j) + cf0 i j * (4 - cT s i)
    simp only [cf1, cf2, cf3, cf0, cT, Fin.lt_def, a1, a2]; exact h

theorem farkas4 (v : V) (h i k j : Fin 8) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j) (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) + l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) + l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]; linear_combination v.1 * hx + v.2.1 * hy
  linarith

def lev (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := (n - Cc s i) / gc i
theorem lev_mul (s : Fin 16) (i : Fin 8) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) : gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)
def Rb (s : Fin 16) (i j : Fin 8) (n : ℤ) : ℤ := n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j
def hi (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)
def lo (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))
theorem pot_le_iff (s : Fin 16) (i j : Fin 8) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]; constructor <;> intro h <;> linarith
theorem le_hi_iff (s : Fin 16) (i : Fin 8) (n u : ℤ) : u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]
theorem lo_le_iff (s : Fin 16) (i : Fin 8) (n u : ℤ) : lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]; constructor <;> intro h <;> linarith
theorem ka_self (i : Fin 8) : ka i i = gc i := by obtain ⟨h1, h2, -, hb⟩ := prim i; rw [ka, h1, h2]; linear_combination (gc i) * hb
theorem Dm_self (i : Fin 8) : Dm i i = 0 := by obtain ⟨h1, h2, -, -⟩ := prim i; rw [Dm, h1, h2]; ring
theorem pot_par_self (s : Fin 16) (i : Fin 8) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) : pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]; ring

theorem par_piece (s : Fin 16) (i : Fin 8) (n u : ℤ) (hn : 4 ≤ n)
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
  have cc := certC_ok s i j e1 e2 e3; simp only [certC, cT_eq] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2; rw [hi']; linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 4 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)
theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega

noncomputable def PF (s : Fin 16) (i : Fin 8) (n : ℤ) : Finset V := (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)
theorem piece_eq (s : Fin 16) (i : Fin 8) (n : ℤ) (hn : 4 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v; simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]; constructor
    · rintro ⟨-, hs, hv⟩; obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i; rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']; exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']; exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]; apply Finset.filter_false_of_mem; rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv; apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

def inner (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0
theorem card_piece (s : Fin 16) (i : Fin 8) (n : ℤ) (hn : 4 ≤ n) : (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]; split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}
theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩
theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 16 × Fin 8, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_); rw [PF, Finset.filter_filter]; congr 1
  apply Finset.filter_congr; intro v _; constructor
  · rintro ⟨h1, h2⟩; rw [← h2]; exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by rw [h1, h3]⟩
def S (n : ℤ) : ℤ := ∑ p : Fin 16 × Fin 8, inner p.1 p.2 n

def LqN (k : ℕ) : ℤ := ctab 10127624197330734220 8 0 k
def Lq (i : Fin 8) : ℤ := LqN i.val
def mhN (k : ℕ) : ℤ := ctab 42221505972536262 7 35 k
def mh (i : Fin 8) : ℤ := mhN i.val
def mkN (k : ℕ) : ℤ := ctab 332260550304519 7 35 k
def mk (i : Fin 8) : ℤ := mkN i.val
theorem shift_ok : ∀ i : Fin 8, (140 : ℤ) = gc i * Lq i ∧
    140 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    140 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by decide +kernel
theorem inner_shift (s : Fin 16) (i : Fin 8) (n : ℤ) :
    inner s i (n + 140) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i; have hg := (prim i).2.2.1
  have hx : n + 140 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 140 - Cc s i) % gc i = (n - Cc s i) % gc i := by rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 140) = lev s i n + Lq i := by rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 140) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 140) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]; split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1), Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring
def Gs (n : ℤ) : ℤ := ∑ q : Fin 16 × Fin 8, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
theorem S_shift (n : ℤ) : S (n + 140) = S n + Gs n := by simp only [S, Gs, inner_shift, Finset.sum_add_distrib]
theorem Gs_periodic (x q : ℤ) : Gs (x + 140 * q) = Gs x := by
  simp only [Gs]; refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 140 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]
theorem mhk_nonneg : ∀ i : Fin 8, 0 ≤ mh i + mk i := by decide +kernel
def gsN (c : ℕ) (n : ℤ) : ℤ := if (n - cTN c) % gcN (c % 8) = 0 then mhN (c % 8) + mkN (c % 8) else 0
theorem gsN_eq (s : Fin 16) (i : Fin 8) (n : ℤ) : gsN (i.val + 8 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt; have h : (i.val + 8 * s.val) % 8 = i.val := by omega
  rw [gsN, h, ← cT_eq]; rfl
def GsN (n : ℤ) : ℤ := ((List.range (16 * 8)).map fun c => gsN c n).sum

def uhN (k : ℕ) : ℤ := ctab 1612210200 4 4 k
def uh (i : Fin 8) : ℤ := uhN i.val
def dhN (k : ℕ) : ℤ := ctab 258218377712 5 0 k
def dh (i : Fin 8) : ℤ := dhN i.val
def ukN (k : ℕ) : ℤ := ctab 109119105 4 4 k
def uk (i : Fin 8) : ℤ := ukN i.val
def dkN (k : ℕ) : ℤ := ctab 557825138191 5 0 k
def dk (i : Fin 8) : ℤ := dkN i.val
def vhN (k : ℕ) : ℤ := ctab 10760367465824989518014730853337820062311282414372100008131955773254512929439706945757751233256815908652880931698396 3 4 k
def vh (s : Fin 16) (i : Fin 8) : ℤ := vhN (i.val + 8 * s.val)
def vkN (k : ℕ) : ℤ := ctab 33131709195049222774263165244897690778385832942845135700308579606767402790305414143484094298667494858840177028253988 3 4 k
def vk (s : Fin 16) (i : Fin 8) : ℤ := vkN (i.val + 8 * s.val)
def levT (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := (n - cT s i) / gc i
def innerT (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then (uh i * levT s i n + vh s i) / dh i + (uk i * levT s i n + vk s i) / dk i + 1 else 0
theorem tab_ok : ∀ s : Fin 16, ∀ i : Fin 8, uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by decide +kernel
theorem inner_eq (s : Fin 16) (i : Fin 8) (n : ℤ) : inner s i n = innerT s i n := by
  have hl : levT s i n = lev s i n := by rw [levT, lev, cT_eq]
  rw [inner, innerT, cT_eq, hl]; split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tab_ok s i; have hc := lev_mul s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]; ring
  · rfl
def ST (n : ℤ) : ℤ := ∑ p : Fin 16 × Fin 8, innerT p.1 p.2 n
theorem S_eq_ST (n : ℤ) : S n = ST n := by simp only [S, ST, inner_eq]
def innerN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 8) = 0 then
    (uhN (c % 8) * ((n - cTN c) / gcN (c % 8)) + vhN c) / dhN (c % 8) +
      (ukN (c % 8) * ((n - cTN c) / gcN (c % 8)) + vkN c) / dkN (c % 8) + 1
  else 0
theorem innerN_eq (s : Fin 16) (i : Fin 8) (n : ℤ) : innerN (i.val + 8 * s.val) n = innerT s i n := by
  have hi := i.isLt; have h : (i.val + 8 * s.val) % 8 = i.val := by omega
  rw [innerN, h]; rfl
theorem sum_range_list (f : ℕ → ℤ) (N : ℕ) : ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
def STN (n : ℤ) : ℤ := ((List.range (16 * 8)).map fun c => innerN c n).sum
theorem ST_eq_STN (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 16 × Fin 8 => innerT q.1 q.2 n)
    (fun c : Fin (16 * 8) => innerN c.val n) (fun q => (innerN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => innerN c n) (16 * 8), sum_range_list]
theorem Gs_eq_GsN (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 16 × Fin 8 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (16 * 8) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (16 * 8), sum_range_list]

def dv (t : ℕ) : ℕ := [768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 768].getD (t % 140) 0
def b (n : ℕ) : ℕ := if n < 4 then [1, 5, 11, 17].getD n 0 else dv (n - 4) * ((n - 4) / 140) + [23, 27, 31, 38, 45, 51, 55, 59, 65, 71, 78, 83, 87, 93, 99, 105, 109, 114, 121, 127, 133, 137, 141, 147, 154, 161, 165, 169, 175, 181, 187, 192, 197, 203, 209, 215, 219, 223, 230, 237, 243, 247, 251, 257, 263, 270, 275, 279, 285, 291, 297, 301, 306, 313, 319, 325, 329, 333, 339, 346, 353, 357, 361, 367, 373, 379, 384, 389, 395, 401, 407, 411, 415, 422, 429, 435, 439, 443, 449, 455, 462, 467, 471, 477, 483, 489, 493, 498, 505, 511, 517, 521, 525, 531, 538, 545, 549, 553, 559, 565, 571, 576, 581, 587, 593, 599, 603, 607, 614, 621, 627, 631, 635, 641, 647, 654, 659, 663, 669, 675, 681, 685, 690, 697, 703, 709, 713, 717, 723, 730, 737, 741, 745, 751, 757, 763, 768, 773, 779, 785].getD ((n - 4) % 140) 0
theorem b_step (n : ℕ) (hn : 4 ≤ n) : b (n + 140) = b n + dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 140 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 140 - 4 = n - 4 + 140 by omega, dv, dv, Nat.add_mod_right, Nat.add_div_right _ (by norm_num : 0 < 140)]
  ring
theorem grow_base : ∀ t : ℕ, t < 140 → (dv t : ℤ) = GsN (4 + (t : ℤ)) := by decide +kernel
theorem grow (n : ℕ) (hn : 4 ≤ n) : (dv (n - 4) : ℤ) = Gs n := by
  have h1 := grow_base ((n - 4) % 140) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 4) % 140) = dv (n - 4) := by rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 140 ∣ 140)]
  rw [e1, ← Gs_eq_GsN] at h1; rw [h1]
  have e : (((4 : ℤ) + (((n - 4) % 140 : ℕ) : ℤ)) + 140 * (((n - 4) / 140 : ℕ) : ℤ)) = n := by
    have := Nat.mod_add_div (n - 4) 140; omega
  rw [← e, Gs_periodic]

theorem period_ok : ∀ r : ℕ, r < 140 →
    ((List.range (16 * 8)).all fun c => decide (0 ≤ innerN c (4 + (r : ℤ)))) = true ∧
      STN (4 + (r : ℤ)) = b (4 + r) := by decide +kernel
theorem inner_nonneg (s : Fin 16) (i : Fin 8) (n : ℤ) (hn : 4 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4 + t := ⟨(n - 4).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 140
    · rw [inner_eq, ← innerN_eq]; have hc : i.val + 8 * s.val < 16 * 8 := by have := i.isLt; have := s.isLt; omega
      exact of_decide_eq_true (List.all_eq_true.1 (period_ok t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 140) (by omega) (by omega)
      have e : (4 : ℤ) + t = (4 + (t - 140 : ℕ)) + 140 := by push_cast [Nat.cast_sub (by omega : 140 ≤ t)]; ring
      rw [e, inner_shift]; have hpos := mhk_nonneg i; split_ifs <;> linarith
theorem cnt_eq_S (n : ℤ) (hn : 4 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]; exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)
theorem S_eq_b (n : ℕ) (hn : 4 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 144
    · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + r := ⟨n - 4, by omega⟩
      rw [S_eq_ST, ST_eq_STN]; push_cast; exact (period_ok r (by omega)).2
    · have h1 := ih (n - 140) (by omega) (by omega)
      have h2 := S_shift ((n - 140 : ℕ) : ℤ)
      have h3 := b_step (n - 140) (by omega)
      have h4 := grow (n - 140) (by omega)
      rw [show n - 140 + 140 = n by omega] at h3
      rw [show ((n - 140 : ℕ) : ℤ) + 140 = n by omega] at h2
      rw [h2, h1, h3]; push_cast; linarith

theorem small_box (x y : ℤ) (s : Fin 16) (h : F (x, y, s) ≤ 3) :
    (-2) ≤ x ∧ x ≤ 2 ∧ (-2) ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; omega
def smallL : List V := [((-1), (-1), 1), ((-1), (-1), 5), ((-1), (-1), 7), ((-1), (-1), 9), ((-1), (-1), 10), ((-1), (-1), 11), ((-1), (-1), 12), ((-1), (-1), 14), ((-1), (-1), 15), ((-1), 0, 2), ((-1), 0, 6), ((-1), 0, 8), ((-1), 0, 10), ((-1), 0, 12), ((-1), 0, 14), (0, (-1), 1), (0, (-1), 3), (0, (-1), 4), (0, (-1), 5), (0, (-1), 7), (0, (-1), 9), (0, (-1), 11), (0, (-1), 13), (0, (-1), 15), (0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 6), (0, 0, 7), (0, 0, 9), (0, 0, 12), (0, 0, 13), (0, 0, 15)]
def smallOK : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b => (List.finRange 16).all fun s =>
    decide (3 < F ((a : ℤ) + (-2), (b : ℤ) + (-2), s)) ||
      decide (((a : ℤ) + (-2), (b : ℤ) + (-2), s) ∈ smallL)
theorem smallOK_eq : smallOK = true := by decide +kernel
theorem small_mem (v : V) (hF : F v ≤ 3) : v ∈ smallL := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s hF
  have h := smallOK_eq; unfold smallOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x - (-2)).toNat (by omega) (y - (-2)).toNat (by omega) s
  have ex : (((x - (-2)).toNat : ℕ) : ℤ) + (-2) = x := by omega
  have ey : (((y - (-2)).toNat : ℕ) : ℤ) + (-2) = y := by omega
  rw [ex, ey] at h'; simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · omega
  · exact h1
theorem cnt_small (n : ℤ) (hn : n ≤ 3) : cnt n = ((smallL.filter (fun v => decide (F v = n))).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨small_mem v (by omega), h⟩, fun h => h.2⟩
theorem small_ok : ∀ n : ℕ, n < 4 → ((smallL.filter (fun v => decide (F v = (n : ℤ)))).toFinset).card = b n := by decide +kernel
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]; congr 1; ext v; simp only [Set.mem_ofPred_eq, dist_eq]; have := F_nonneg v; omega
theorem a_eq_S (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = S n := by rw [a_eq_cnt]; exact cnt_eq_S n (by exact_mod_cast hn)
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 4 ∨ 4 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]; exact small_ok n h
  · have h1 := a_eq_S n h; rw [S_eq_b n h] at h1; exact_mod_cast h1

theorem drec_base : ∀ t : ℕ, t < 140 → (dv (t + 12) : ℤ) = (dv (t + 7) : ℤ) + (dv (t + 5) : ℤ) - (dv (t + 0) : ℤ) := by decide +kernel
theorem drec (t : ℕ) : (dv (t + 12) : ℤ) = (dv (t + 7) : ℤ) + (dv (t + 5) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 140 + o) := fun o => by rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 5, e 7, e 12]
  exact drec_base (t % 140) (Nat.mod_lt _ (by norm_num))

theorem recur_base : ∀ q : ℕ, q < 143 → (b (q + 13) : ℤ) = (b (q + 8) : ℤ) + (b (q + 6) : ℤ) - (b (q + 1) : ℤ) := by decide +kernel
theorem b_recur (q : ℕ) : (b (q + 13) : ℤ) = (b (q + 8) : ℤ) + (b (q + 6) : ℤ) - (b (q + 1) : ℤ) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 143 ∨ 143 ≤ q by omega) with hq | hq
    · exact recur_base q hq
    · obtain ⟨u, rfl⟩ : ∃ u, q = u + 143 := ⟨q - 143, by omega⟩
      have h0 : (b ((u + 3) + 13) : ℤ) = (b ((u + 3) + 8) : ℤ) + (b ((u + 3) + 6) : ℤ) - (b ((u + 3) + 1) : ℤ) := ih (u + 3) (by omega)
      have st0 : b (u + 156) = b (u + 16) + dv (u + 12) := by
        have h := b_step (u + 16) (by omega)
        rw [show u + 16 + 140 = u + 156 by omega, show u + 16 - 4 = u + 12 by omega] at h
        exact h
      have st1 : b (u + 151) = b (u + 11) + dv (u + 7) := by
        have h := b_step (u + 11) (by omega)
        rw [show u + 11 + 140 = u + 151 by omega, show u + 11 - 4 = u + 7 by omega] at h
        exact h
      have st2 : b (u + 149) = b (u + 9) + dv (u + 5) := by
        have h := b_step (u + 9) (by omega)
        rw [show u + 9 + 140 = u + 149 by omega, show u + 9 - 4 = u + 5 by omega] at h
        exact h
      have st3 : b (u + 144) = b (u + 4) + dv (u + 0) := by
        have h := b_step (u + 4) (by omega)
        rw [show u + 4 + 140 = u + 144 by omega, show u + 4 - 4 = u + 0 by omega] at h
        exact h
      have hd := drec u
      rw [show (u + 3) + 13 = u + 16 by omega, show (u + 3) + 8 = u + 11 by omega, show (u + 3) + 6 = u + 9 by omega, show (u + 3) + 1 = u + 4 by omega] at h0
      rw [show u + 143 + 13 = u + 156 by omega, show u + 143 + 8 = u + 151 by omega, show u + 143 + 6 = u + 149 by omega, show u + 143 + 1 = u + 144 by omega]
      omega

theorem recur : ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
  rw [show q + 13 - 5 = q + 8 by omega, show q + 13 - 7 = q + 6 by omega, show q + 13 - 12 = q + 1 by omega]
  simp only [a_eq_b]
  exact b_recur q

theorem bv0 : b 0 = 1 := by decide
theorem bv1 : b 1 = 5 := by decide
theorem bv2 : b 2 = 11 := by decide
theorem bv3 : b 3 = 17 := by decide
theorem bv4 : b 4 = 23 := by decide
theorem bv5 : b 5 = 27 := by decide
theorem bv6 : b 6 = 31 := by decide
theorem bv7 : b 7 = 38 := by decide
theorem bv8 : b 8 = 45 := by decide
theorem bv9 : b 9 = 51 := by decide
theorem bv10 : b 10 = 55 := by decide
theorem bv11 : b 11 = 59 := by decide
theorem bv12 : b 12 = 65 := by decide

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - X ^ 7 - X ^ 5 + 1) =
      (X + 1) ^ 4 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + X ^ 3 - X ^ 2 + X + 1) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 12 - X ^ 7 - X ^ 5 + 1) = C 1 * A - C 1 * (A * X ^ 5) - C 1 * (A * X ^ 7) + C 1 * (A * X ^ 12) := by simp only [map_ofNat, map_one, map_neg]; ring
  have e2 : ((X + 1) ^ 4 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + X ^ 3 - X ^ 2 + X + 1) : ℚ⟦X⟧) = C 1 + X ^ 1 * C 5 + X ^ 2 * C 11 + X ^ 3 * C 17 + X ^ 4 * C 23 + X ^ 5 * C 26 + X ^ 6 * C 26 + X ^ 7 * C 26 + X ^ 8 * C 23 + X ^ 9 * C 17 + X ^ 10 * C 11 + X ^ 11 * C 5 + X ^ 12 * C 1 := by simp only [map_ofNat, map_one, map_neg]; ring
  rw [e1, e2]; ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', coeff_C, hc]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> norm_num [bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
    have h : (b ((q + 0) + 13) : ℤ) = (b ((q + 0) + 8) : ℤ) + (b ((q + 0) + 6) : ℤ) - (b ((q + 0) + 1) : ℤ) := b_recur (q + 0)
    rw [show (q + 0) + 13 = q + 13 by omega, show (q + 0) + 8 = q + 8 by omega, show (q + 0) + 6 = q + 6 by omega, show (q + 0) + 1 = q + 1 by omega] at h
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 13 - 5 = q + 8 by omega, show 5 ≤ q + 13 by omega, show q + 13 - 7 = q + 6 by omega, show 7 ≤ q + 13 by omega, show q + 13 - 12 = q + 1 by omega, show 12 ≤ q + 13 by omega, show ¬ q + 13 = 0 by omega, show ¬ q + 13 = 1 by omega, show ¬ q + 13 = 2 by omega, show ¬ q + 13 = 3 by omega, show ¬ q + 13 = 4 by omega, show ¬ q + 13 = 5 by omega, show ¬ q + 13 = 6 by omega, show ¬ q + 13 = 7 by omega, show ¬ q + 13 = 8 by omega, show ¬ q + 13 = 9 by omega, show ¬ q + 13 = 10 by omega, show ¬ q + 13 = 11 by omega, show ¬ q + 13 = 12 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - X ^ 7 - X ^ 5 + 1) =
          (X + 1) ^ 4 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + X ^ 3 - X ^ 2 + X + 1) ∧
        ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12) :=
  ⟨Count.gf, Count.recur⟩

end OMA.S_oeis_a314228

theorem OMA.solution : type_of% @OMA.S_oeis_a314228.main :=
  OMA.S_oeis_a314228.conjecture
