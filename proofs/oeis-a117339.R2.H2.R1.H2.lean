import OMAReductions.R_oeis_a117339_R2_H2_R1

/-!
All 1,953 positive initial pairs with sum below 64 return after six more
steps once they have reached index 40. The certificate assigns each pair a
level between 0 and 40. At level zero, six steps restore the pair. At every
other level, a short trajectory to another pair of sum below 64 decreases
the level by exactly the number of steps. Each trajectory is checked in the
kernel against the recurrence, and determinism propagates the equality.
-/
namespace OMA.A117339Small
open OMA.S_oeis_a117339

private def advance (v : Nat × Nat) : Nat × Nat := (v.2, reduceSum (v.1 + v.2))

private def run : Nat → Nat × Nat → Nat × Nat
  | 0, v => v
  | n + 1, v => advance (run n v)

private theorem run_terms (a b n : Nat) :
    run n (a, b) = (term a b n, term a b (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih]
    rfl



/-- Each ten-bit field records a distance to the final cycle and a shorter
jump to the next seed having sum below 64. Correctness of both is checked
by the finite row certificates. -/
private def packed : Array Nat := #[0, 505070351758024803957678225389616880773464894282600832577106346987673308886125597199210971907151998315624612950221408229000637182137998817056368864492601926551188508625970724195557883020288, 756477967019272343481400485975885681664129085419235080281782867373278024184803719958059007398899643653041652791168717931415283079092460831031737422862717330283479423011890678668774638592, 805853145052146278024376035389243604265132393771758333898148299195499379971157662327364721266294552158542173600260396212943345230432825545553827019155769371955453687669986993882825728, 591887752121930341338489783136386760759188186334365092571349253751048733420226188877040759562862693693652809583381955366461426988371826433860984017970653024489676402483104861733888, 1037431971521863692854033215288659510426957720468851194973647663660367243302842773298652232680601077090705453866681260488335734361924223560593137194278205360783487701636135027712, 317017454611308348963130817868784572594129643955055004382609770356521199333112115329492431698130618058155076254123819357618095414852685520416446513744363636336005382218482688, 369970353769392824085477782838467455708557255005535801553330596438513851394106536686655365886570833149927220181075831633253563908953893936629062329864416739251907876570112, 833159771917220067075298433825489766304505966850638026723341621201565158042538784389766723509501498480421267426479603324723401704116799711148892453488497994626243789824, 349232701039213768451241685749738124566918079650390710834789330755452261366111835945016184988277855460826707715128635986566528637646517783270932820709167738580403200, 1522176806526128990121009364195774965583560040474685142956235492358389836141466386332750314211809188430754773090536690994913019849266391057928868089023908841309184, 662833693011264567414372467652507551671121269248778555653478790951941329019023366623208577104603922004091978938805488888704346226602353582187894277575936263168, 271721459821765100026624215617496107800311627435610625244509328945712273660273957684065539763060654122227642680018625697324394997850182555617002415266513920, 370000190136224630380095240701737959549988141891004865658980128731260184093416684131577869805193276785392317760920190204071728562063684635523082156540928, 1384412527231458365783169943302958277217304862846554627876663318182456067980353250839072058328388296282907629111175330911089664614404282819130304791552, 602696836983046334185914609528334399323622069923869587681737278172032140860317526260027385882362156578998094311343383054472461288587494748964897792, 393603852314032517066225794833183615230267889133011655618106029107003776284346666395802726398101337909738291570473538941301320911960334446724096, 289296903004404888900806272862617632263650413125028309280714213007592464456848017312466428924553385122396983725803163949692211428522695328768, 375143549077132793814553034207151423186579720763299069837102709697167533498513916072608506770721181908206426186971387283577619233574765568, 184774147475694882512438676116988782702961474415842154092599608496967051444217845026797786832399128854312447443256069499654164878410752, 402213502031970021268652661300618576522883170006604149861411005892514674302212960111498903255285673767251942391820660588593468703744, 523051662859103122383649398418433762724993865250958395954799312623479522083060411826705743102632353874036034672890887509847868416, 468237118729115345699676645590509944419200244591493987728234020395727641503411949246490052332737189989695481163147385769116672, 1035888679792280496864086888912527484938657085013004942596597203636459876396607073153248488610592864211947088766069829387264, 567549198117279968836894594692372165074966647332881351586343047795414720181641356018404873511677266181995556975798207488, 1105798433857757971828760502025912769007637554634963222038714920337121376828013195811613453549580630856740645312168960, 1041402648540856183905933034197655769943401184963983897178009683478129996163246387303412052782800414812465287054336, 228545101613197029151353254034404104387088610336375593948309825836160202857083902401937093028169160082607784960, 332703097250561267814849922281712210164080641551903964568569319608940891038027085604946467016879013593596928, 539851933320277979286724276283636328240001907073636224438747657429112390187450876803193974058683641103360, 177238269982628006891579610035648101584706640859332829019647413724934031357562804799968263667469960192, 959127118698265913112023361491017092699506630850464041692225932166868522439051231840936522075554816, 269315046523933201774656251982174660095214399908152015795812634672787634656146781800984229217280, 393277814857310678344637565655084287364535471916323250991282154127674649404571199809174668288, 861521935925816282025143002609644510551362059426041841359993559102802598479938126097761280, 126610373806524833460545284908446912731162258426970691267067963433457224337604499080192, 153788746018147396611123723555633299851556080613983937796007384827055343786955686912, 179856075241998138777344204142675732651761000538417758628732783892936081361896448, 783464416872134283994115173467292163468117102490958251197809246643017089057792, 341058731371354855275457089591393343544640230095213652371768859323419444224, 388332918154583536679974773812441709645204800192138291740407815422100480, 675791346073629333592516904681475638847377579051400702535964684452864, 133339179147579745221218335300643680811100946315010518507041555456, 155925003887996294186323331441135648148649099058541757440672768, 227644774723279236084092933438173783680750216436170079257600, 148749419848056562686310759979188974880004459664956752896, 648136839666078892575563666392835078248994506814915584, 142018553607022150190673237504863797910388027376640, 184205682614090252946719243362539194144632374272, 157544148314886121669861768238639856701457408, 589413094140884675426576843226632256783360, 256958199756194262563640191746586133504, 188303382576259397391012805830001664, 366867964077024378172528038937600, 100313305840387859840460997632, 117286176753009162049668096, 152371427927041395164160, 222587160396848727040, 487551015539082240, 71486711923712, 155710489600, 68191232, 443392]
private def code (a b : Nat) : Nat := (packed[a]?.getD 0 >>> (10 * b)) % 1024
private def level (a b : Nat) : Nat := min 40 (code a b / 16)
private def jump (a b : Nat) : Nat := code a b % 16

private def check (a b : Nat) : Bool :=
  if level a b = 0 then run 6 (a, b) == (a, b)
  else
    let j := jump a b
    let v := run j (a, b)
    decide (0 < j ∧ 0 < v.1 ∧ 0 < v.2 ∧ v.1 + v.2 < 64 ∧
      j + level v.1 v.2 = level a b)

private def row (a : Nat) : Bool :=
  (List.range (63 - a)).all fun j => check a (j + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at1 : row 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at2 : row 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at3 : row 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at4 : row 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at5 : row 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at6 : row 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at7 : row 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at8 : row 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at9 : row 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at10 : row 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at11 : row 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at12 : row 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at13 : row 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at14 : row 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at15 : row 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at16 : row 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at17 : row 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at18 : row 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at19 : row 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at20 : row 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at21 : row 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at22 : row 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at23 : row 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at24 : row 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at25 : row 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at26 : row 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at27 : row 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at28 : row 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at29 : row 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at30 : row 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at31 : row 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at32 : row 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at33 : row 33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at34 : row 34 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at35 : row 35 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at36 : row 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at37 : row 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at38 : row 38 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at39 : row 39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at40 : row 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at41 : row 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at42 : row 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at43 : row 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at44 : row 44 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at45 : row 45 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at46 : row 46 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at47 : row 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at48 : row 48 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at49 : row 49 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at50 : row 50 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at51 : row 51 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at52 : row 52 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at53 : row 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at54 : row 54 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at55 : row 55 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at56 : row 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at57 : row 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at58 : row 58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at59 : row 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at60 : row 60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at61 : row 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem at62 : row 62 = true := by decide +kernel

private theorem rows (a : Nat) (ha : 0 < a) (h : a < 63) : row a = true := by
  match a with
  | 0 => omega
  | 1 => exact at1
  | 2 => exact at2
  | 3 => exact at3
  | 4 => exact at4
  | 5 => exact at5
  | 6 => exact at6
  | 7 => exact at7
  | 8 => exact at8
  | 9 => exact at9
  | 10 => exact at10
  | 11 => exact at11
  | 12 => exact at12
  | 13 => exact at13
  | 14 => exact at14
  | 15 => exact at15
  | 16 => exact at16
  | 17 => exact at17
  | 18 => exact at18
  | 19 => exact at19
  | 20 => exact at20
  | 21 => exact at21
  | 22 => exact at22
  | 23 => exact at23
  | 24 => exact at24
  | 25 => exact at25
  | 26 => exact at26
  | 27 => exact at27
  | 28 => exact at28
  | 29 => exact at29
  | 30 => exact at30
  | 31 => exact at31
  | 32 => exact at32
  | 33 => exact at33
  | 34 => exact at34
  | 35 => exact at35
  | 36 => exact at36
  | 37 => exact at37
  | 38 => exact at38
  | 39 => exact at39
  | 40 => exact at40
  | 41 => exact at41
  | 42 => exact at42
  | 43 => exact at43
  | 44 => exact at44
  | 45 => exact at45
  | 46 => exact at46
  | 47 => exact at47
  | 48 => exact at48
  | 49 => exact at49
  | 50 => exact at50
  | 51 => exact at51
  | 52 => exact at52
  | 53 => exact at53
  | 54 => exact at54
  | 55 => exact at55
  | 56 => exact at56
  | 57 => exact at57
  | 58 => exact at58
  | 59 => exact at59
  | 60 => exact at60
  | 61 => exact at61
  | 62 => exact at62
  | a + 63 => omega

private lemma run_add (m n : Nat) (v : Nat × Nat) :
    run (m + n) v = run n (run m v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg advance ih

private lemma propagate (a b s d : Nat)
    (hfix : run d (run s (a, b)) = run s (a, b)) :
    ∀ n ≥ s, term a b (n + d) = term a b n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = s + k := ⟨n - s, by omega⟩
  have shift : s + k + d = (s + d) + k := by omega
  have states : run (s + k + d) (a, b) = run (s + k) (a, b) := by
    rw [shift, run_add (s + d) k, run_add s d, hfix, run_add s k]
  rw [run_terms, run_terms] at states
  exact congrArg Prod.fst states


private theorem check_seed (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hs : a + b < 64) :
    check a b = true := by
  have hc := rows a ha (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  exact (List.all_eq_true.mp hc) j (List.mem_range.mpr (by omega))

private theorem hit (r a b : Nat) (hr : level a b = r) (ha : 0 < a) (hb : 0 < b)
    (hs : a + b < 64) : run 6 (run r (a, b)) = run r (a, b) := by
  induction r using Nat.strong_induction_on generalizing a b with
  | h r ih =>
    have hc := check_seed a b ha hb hs
    by_cases h0 : level a b = 0
    · have er : r = 0 := hr.symm.trans h0
      rw [er]
      rw [check, if_pos h0] at hc
      exact eq_of_beq hc
    · rw [check, if_neg h0] at hc
      let j := jump a b
      let v := run j (a, b)
      obtain ⟨hj, hx, hy, hsum, hnum⟩ :
          0 < j ∧ 0 < v.1 ∧ 0 < v.2 ∧ v.1 + v.2 < 64 ∧
          j + level v.1 v.2 = level a b := of_decide_eq_true hc
      have hlt : level v.1 v.2 < r := by omega
      have hh := ih (level v.1 v.2) hlt v.1 v.2 rfl hx hy hsum
      have e : r = j + level v.1 v.2 := by omega
      rw [e, run_add j (level v.1 v.2)]
      exact hh

private theorem small_period (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hs : a + b < 64) :
    ∀ n ≥ 40, term a b (n + 6) = term a b n := by
  have fix := hit (level a b) a b rfl ha hb hs
  have hl : level a b ≤ 40 := Nat.min_le_left _ _
  intro n hn
  exact propagate a b _ 6 fix n (by omega)

end OMA.A117339Small


theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1.H2 := by
  intro a b ha hb _ hs
  exact ⟨40, 6, by decide, OMA.A117339Small.small_period a b ha hb hs⟩
