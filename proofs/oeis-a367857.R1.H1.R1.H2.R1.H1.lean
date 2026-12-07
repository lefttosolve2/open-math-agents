import OMAReductions.R_oeis_a367857_R1_H1_R1_H2_R1
import Mathlib


namespace OMA.P_a367857_binary_cert

structure State where
  lo : ℕ
  hi : ℕ
  shift : ℕ
  suffix : ℕ
  deriving DecidableEq

def Valid (n : ℕ) (s : State) : Prop :=
  s.lo * 2^s.shift ≤ 3^n ∧ 3^n ≤ s.hi * 2^s.shift ∧ s.suffix = 3^n % 2^32

def step (s : State) : State :=
  let a := 3 * s.lo
  let b := 3 * s.hi
  let r := (3 * s.suffix) % 2^32
  if (2 : ℕ)^62 ≤ b then ⟨a/4, (b+3)/4, s.shift+2, r⟩
  else ⟨a, b, s.shift, r⟩

theorem initialValid : Valid 0 ⟨1, 1, 0, 1⟩ := by
  unfold Valid
  decide

theorem stepValid {n s} : Valid n s → Valid (n+1) (step s) := by
  rintro ⟨hlo, hhi, hsuffix⟩
  have hlo' : 3 * s.lo * 2^s.shift ≤ 3^(n+1) := by
    rw [pow_succ]
    calc
      _ = (s.lo * 2^s.shift) * 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 3 hlo
  have hhi' : 3^(n+1) ≤ 3 * s.hi * 2^s.shift := by
    rw [pow_succ]
    calc
      _ ≤ (s.hi * 2^s.shift) * 3 := Nat.mul_le_mul_right 3 hhi
      _ = _ := by ring
  have hr : (3 * s.suffix) % 2^32 = 3^(n+1) % 2^32 := by
    simp only [hsuffix, Nat.mul_mod_mod, pow_succ' (3 : ℕ) n]
  unfold step
  dsimp only
  split
  · refine ⟨?_, ?_, hr⟩
    · change 3 * s.lo / 4 * 2^(s.shift+2) ≤ 3^(n+1)
      rw [pow_add (2 : ℕ) s.shift 2, show (2:ℕ)^2 = 4 from rfl]
      calc
        _ = (3 * s.lo / 4 * 4) * 2^s.shift := by ring
        _ ≤ 3 * s.lo * 2^s.shift := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ _ := hlo'
    · change 3^(n+1) ≤ (3 * s.hi + 3) / 4 * 2^(s.shift+2)
      have hround : 3 * s.hi ≤ (3 * s.hi + 3) / 4 * 4 := by omega
      rw [pow_add (2 : ℕ) s.shift 2, show (2:ℕ)^2 = 4 from rfl]
      calc
        _ ≤ 3 * s.hi * 2^s.shift := hhi'
        _ ≤ ((3 * s.hi + 3) / 4 * 4) * 2^s.shift := Nat.mul_le_mul_right _ hround
        _ = _ := by ring
  · exact ⟨hlo', hhi', hr⟩

end OMA.P_a367857_binary_cert

namespace OMA.P_a367857_binary_cert

open Nat

def mismatch (s : State) : Bool :=
  let w := s.lo.log2 + 1
  decide (32 ≤ w ∧ s.hi < 2^w) &&
  (List.range 32).any fun i =>
    let k := w-32+i
    decide (s.lo / 2^k = s.hi / 2^k ∧ s.lo / 2^k % 2 ≠ s.suffix / 2^(31-i) % 2)

private theorem mirrored {xs : List ℕ} (pal : xs.Palindrome) {i j : ℕ}
    (eq : i+j+1=xs.length) : xs.getD i 0 = xs.getD j 0 := by
  have h := List.getElem?_reverse' (l := xs) eq
  rw [pal.reverse_eq] at h
  simpa only [List.getD_eq_getElem?_getD] using
    congrArg (fun v : Option ℕ => v.getD 0) h

theorem mismatchSound {n : ℕ} {s : State} (valid : Valid n s)
    (test : mismatch s = true) : ¬ (Nat.digits 2 (3^n)).Palindrome := by
  intro pal
  obtain ⟨hl,hu,hs⟩ := valid
  let w := s.lo.log2 + 1
  simp only [mismatch, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨hw,hhi⟩,bits⟩ := test
  change 32 ≤ w at hw
  change s.hi < 2^w at hhi
  obtain ⟨i,hi,hb⟩ := List.any_eq_true.mp bits
  have hi32 := List.mem_range.mp hi
  simp only [decide_eq_true_eq] at hb
  let k := w-32+i
  change s.lo/2^k = s.hi/2^k ∧ s.lo/2^k%2 ≠ s.suffix/2^(31-i)%2 at hb
  have hpos : s.lo ≠ 0 := by
    intro hz
    dsimp [w] at hw
    rw [hz, Nat.log2_zero] at hw
    omega
  have hb0 : (2:ℕ)^(s.shift+w-1) ≤ 3^n := calc
    _ = 2^s.lo.log2 * 2^s.shift := by
      rw [← pow_add]
      congr 1
      dsimp [w]
      omega
    _ ≤ s.lo * 2^s.shift := Nat.mul_le_mul_right _ (Nat.log2_self_le hpos)
    _ ≤ 3^n := hl
  have hb1 : 3^n < (2:ℕ)^(s.shift+w) := calc
    _ ≤ s.hi * 2^s.shift := hu
    _ < 2^w * 2^s.shift := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  have hlen : (Nat.digits 2 (3^n)).length = s.shift+w := by
    have low := (Nat.lt_digits_length_iff (b := 2) (by decide) (3^n)).2 hb0
    have high := (Nat.digits_length_le_iff (b := 2) (by decide) (3^n)).2 hb1
    omega
  have idx : (31-i)+(s.shift+k)+1=(Nat.digits 2 (3^n)).length := by dsimp [k]; omega
  have mirror := mirrored pal idx
  simp only [Nat.getD_digits _ _ (by decide : 2≤2)] at mirror
  have hq0 : s.lo ≤ 3^n/2^s.shift := (Nat.le_div_iff_mul_le (by positivity)).2 hl
  have hq1 : 3^n/2^s.shift ≤ s.hi := Nat.div_le_of_le_mul (by simpa only [mul_comm] using hu)
  have hloQ := Nat.div_le_div_right (c := 2^k) hq0
  have hhiQ := Nat.div_le_div_right (c := 2^k) hq1
  have hquot : 3^n/2^(s.shift+k) = s.lo/2^k := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    omega
  rw [hquot] at mirror
  have m : (3:ℕ)^n ≡ s.suffix [MOD 2^32] := by
    change 3^n % 2^32 = s.suffix % 2^32
    rw [hs, Nat.mod_mod]
  have md := m.of_dvd (pow_dvd_pow (2:ℕ) (show (31-i)+1 ≤ 32 by omega))
  have small := congrArg (fun x : ℕ => x/2^(31-i))
    (show 3^n % 2^((31-i)+1) = s.suffix % 2^((31-i)+1) from md)
  have suffix : (3:ℕ)^n/2^(31-i)%2 = s.suffix/2^(31-i)%2 := by
    simpa only [pow_succ, Nat.mod_mul_right_div_self] using small
  exact hb.2 (mirror.symm.trans suffix)

def scan : ℕ → ℕ → State → Option State
  | 0, _, s => some s
  | k+1, n, s =>
    if (decide (n < 33) || mismatch s) = true then scan k (n+1) (step s) else none

def Span (a b : ℕ) (s t : State) : Prop :=
  (Valid a s → Valid b t) ∧
  (Valid a s → ∀ i : ℕ, a ≤ i → i < b → 33 ≤ i → ¬ (Nat.digits 2 (3^i)).Palindrome)

theorem fromScan {a k : ℕ} {s t : State}
    (checked : scan k a s = some t) : Span a (a+k) s t := by
  induction k generalizing a s t with
  | zero =>
    simp only [scan, Option.some.injEq] at checked
    subst t
    refine ⟨fun h => h, ?_⟩
    intro _ i hlo hhi _
    omega
  | succ k ih =>
    by_cases ok : (decide (a < 33) || mismatch s) = true
    · have htail : scan k (a+1) (step s) = some t := by
        simpa only [scan, if_pos ok] using checked
      have right := ih htail
      constructor
      · intro hv
        have h := right.1 (stepValid hv)
        rwa [show a+1+k=a+(k+1) by omega] at h
      · intro hv i hlo hhi hi33
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · apply mismatchSound hv
          simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
          rcases ok with hbad | hgood
          · omega
          · exact hgood
        · exact right.2 (stepValid hv) i (by omega) (by omega) hi33
    · have hnone : (none : Option State) = some t := by
        simpa only [scan, if_neg ok] using checked
      contradiction

theorem composeSpan {a b c : ℕ} {s t u : State}
    (left : Span a b s t) (right : Span b c t u) : Span a c s u := by
  refine ⟨fun h => right.1 (left.1 h), ?_⟩
  intro h i hlo hhi hi
  by_cases leftOf : i < b
  · exact left.2 h i hlo leftOf hi
  · exact right.2 (left.1 h) i (by omega) hhi hi

end OMA.P_a367857_binary_cert

namespace OMA.P_a367857_binary_cert

private def s0 : State := ⟨1, 1, 0, 1⟩
private def s1 : State := ⟨3122917242119467548, 3122917242119467576, 40, 2038349057⟩
private def s2 : State := ⟨2114760645490075929, 2114760645490075988, 142, 2324068865⟩
private def s3 : State := ⟨1432062472676474983, 1432062472676475049, 244, 1477916417⟩
private def s4 : State := ⟨3879026082732885972, 3879026082732886236, 344, 120648705⟩
private def s5 : State := ⟨2626778446753096451, 2626778446753096683, 446, 3167990017⟩
private def s6 : State := ⟨1778787989861977216, 1778787989861977409, 548, 2650762753⟩
private def s7 : State := ⟨1204550279749809938, 1204550279749810094, 650, 3484691201⟩
private def s8 : State := ⟨3262764049937012058, 3262764049937012550, 750, 1995565057⟩
private def s9 : State := ⟨2209461370050180477, 2209461370050180853, 852, 3099108609⟩
private def s10 : State := ⟨1496191410420334428, 1496191410420334715, 954, 3121111553⟩
private def s11 : State := ⟨4052732067571287960, 4052732067571288821, 1054, 2682330881⟩
private def s12 : State := ⟨2744407750427194725, 2744407750427195364, 1156, 2403523585⟩
private def s13 : State := ⟨1858443582015151530, 1858443582015152000, 1258, 2905446657⟩
private def s14 : State := ⟨1258491033992921250, 1258491033992921592, 1360, 513889793⟩
private def s15 : State := ⟨3408873313061724475, 3408873313061725477, 1460, 144577281⟩
private def s16 : State := ⟨2308402871102572404, 2308402871102573127, 1562, 2418266113⟩
private def s17 : State := ⟨1563192094847472054, 1563192094847472576, 1664, 3660745985⟩
private def s18 : State := ⟨4234216749568493526, 4234216749568495017, 1764, 197806593⟩
private def s19 : State := ⟨2867304591262623246, 2867304591262624314, 1866, 1240139521⟩
private def s20 : State := ⟨1941666217232162357, 1941666217232163125, 1968, 3113534465⟩
private def s21 : State := ⟨1314847299665675886, 1314847299665676435, 2070, 2143781121⟩
private def s22 : State := ⟨3561525469403388504, 3561525469403390061, 2170, 3246603777⟩
private def s23 : State := ⟨2411775054113562281, 2411775054113563388, 2272, 2747792129⟩
private def s24 : State := ⟨1633193125141081211, 1633193125141081989, 2374, 1268103169⟩
private def s25 : State := ⟨4423828465193995395, 4423828465193997576, 2474, 3723261185⟩
private def s26 : State := ⟨2995704853914645000, 2995704853914646542, 2576, 2144088577⟩
private def s27 : State := ⟨2028615630641144776, 2028615630641145862, 2678, 1446309633⟩
private def s28 : State := ⟨1373727245360608551, 1373727245360609314, 2780, 2250681345⟩
private def s29 : State := ⟨3721013515112507565, 3721013515112509701, 2880, 882993409⟩
private def s30 : State := ⟨2519776328672750463, 2519776328672751966, 2982, 2258970113⟩
private def s31 : State := ⟨1706328859261762199, 1706328859261763250, 3084, 2704401153⟩
private def s32 : State := ⟨1155482787427866925, 1155482787427867661, 3186, 2840043521⟩
private def s33 : State := ⟨3129854986147787286, 3129854986147789346, 3286, 3286654209⟩
private def s34 : State := ⟨2119458710440915602, 2119458710440917034, 3388, 370022913⟩
private def s35 : State := ⟨1435243883548973511, 1435243883548974514, 3490, 3300841217⟩
private def s36 : State := ⟨3887643566948673927, 3887643566948676723, 3590, 4109931521⟩
private def s37 : State := ⟨2632613989314676479, 2632613989314678429, 3692, 3418050817⟩
private def s38 : State := ⟨1782739671830320486, 1782739671830321842, 3794, 1845956097⟩
private def s39 : State := ⟨1207226258926406195, 1207226258926407138, 3896, 14404353⟩
private def s40 : State := ⟨3270012471860579914, 3270012471860582536, 3996, 2839119873⟩
private def s41 : State := ⟨2214369818221373601, 2214369818221375422, 4098, 2350925057⟩
private def s42 : State := ⟨1499515287493625715, 1499515287493626981, 4200, 3465544193⟩
private def s43 : State := ⟨4061735449832256942, 4061735449832260455, 4300, 2508766977⟩
private def s44 : State := ⟨2750504613393975927, 2750504613393978363, 4402, 101350401⟩
private def s45 : State := ⟨1862572223558769325, 1862572223558771013, 4504, 1159018753⟩
private def s46 : State := ⟨1261286845722422183, 1261286845722423347, 4606, 2007561729⟩
private def s47 : State := ⟨3416446325292731185, 3416446325292734408, 4706, 3267736321⟩
private def s48 : State := ⟨2313531123628111254, 2313531123628113477, 4808, 1265332225⟩
private def s49 : State := ⟨1566664817875439429, 1566664817875440966, 4910, 916073729⟩
private def s50 : State := ⟨4243623310707140040, 4243623310707144291, 5010, 2840717825⟩
private def s51 : State := ⟨2873674476777714648, 2873674476777717585, 5112, 3365054209⟩
private def s52 : State := ⟨1945979742746674620, 1945979742746676648, 5214, 3109839873⟩
private def s53 : State := ⟨1317768310148559156, 1317768310148560558, 5316, 2695831809⟩
private def s54 : State := ⟨3569437607363308461, 3569437607363312337, 5416, 2743787009⟩
private def s55 : State := ⟨2417132954013583637, 2417132954013586308, 5518, 3874462465⟩
private def s56 : State := ⟨1636821359568244719, 1636821359568246564, 5620, 2413647873⟩
private def s57 : State := ⟨4433656259892736995, 4433656259892742077, 5720, 3277067521⟩
private def s58 : State := ⟨3002359988152768259, 3002359988152771767, 5822, 2790511105⟩
private def s59 : State := ⟨2033122319383138101, 2033122319383140517, 5924, 1574735617⟩
private def s60 : State := ⟨1376779061100231686, 1376779061100233349, 6026, 250498049⟩
private def s61 : State := ⟨3729279965130967962, 3729279965130972540, 6126, 3733522689⟩
private def s62 : State := ⟨2525374159745944818, 2525374159745947963, 6228, 4054631937⟩
private def s63 : State := ⟨1710119569016740719, 1710119569016742886, 6330, 1834582785⟩
private def s64 : State := ⟨1158049760289070026, 1158049760289071515, 6432, 1989099521⟩
private def s65 : State := ⟨3136808142781844136, 3136808142781848239, 6532, 843971841⟩
private def s66 : State := ⟨2124167212418909790, 2124167212418912613, 6634, 3314924033⟩
private def s67 : State := ⟨1438432362112534937, 1438432362112536881, 6736, 1432778497⟩
private def s68 : State := ⟨3896280195411658317, 3896280195411663660, 6836, 113259521⟩
private def s69 : State := ⟨2638462495876714964, 2638462495876718639, 6938, 4272091393⟩
private def s70 : State := ⟨1786700132692195710, 1786700132692198231, 7040, 1645129217⟩
private def s71 : State := ⟨1209908182947874400, 1209908182947876131, 7142, 1443064577⟩
private def s72 : State := ⟨3277276996579071925, 3277276996579076676, 7242, 4286654465⟩
private def s73 : State := ⟨2219289170798398781, 2219289170798402048, 7344, 2206721281⟩
private def s74 : State := ⟨1502846548755010450, 1502846548755012698, 7446, 118989313⟩
private def s75 : State := ⟨4070758833635589339, 4070758833635595516, 7546, 2939182849⟩
private def s76 : State := ⟨2756615020899840252, 2756615020899844491, 7648, 2698124289⟩
private def s77 : State := ⟨1866710037122006464, 1866710037122009372, 7750, 16570625⟩
private def s78 : State := ⟨1264088868511847806, 1264088868511849797, 7852, 4105213441⟩
private def s79 : State := ⟨3424036161415089694, 3424036161415095153, 7952, 2699907841⟩
private def s80 : State := ⟨2318670768867762070, 2318670768867765807, 8054, 716378113⟩
private def s81 : State := ⟨1570145255761528680, 1570145255761531244, 8156, 3070348545⟩
private def s82 : State := ⟨4253050769073701076, 4253050769073708099, 8256, 1792641537⟩
private def s83 : State := ⟨2880058513367511909, 2880058513367516720, 8358, 1798981377⟩
private def s84 : State := ⟨1950302851011403794, 1950302851011407094, 8460, 3710125057⟩
private def s85 : State := ⟨1320695809827749310, 1320695809827751572, 8562, 3851862273⟩
private def s86 : State := ⟨3577367322602300160, 3577367322602306355, 8662, 2844950017⟩
private def s87 : State := ⟨2422502756802844060, 2422502756802848312, 8764, 1310145281⟩
private def s88 : State := ⟨1640457654331234909, 1640457654331237820, 8866, 4163172353⟩
private def s89 : State := ⟨4443505887614481324, 4443505887614489307, 8966, 3434853633⟩
private def s90 : State := ⟨3009029907162385152, 3009029907162390615, 9068, 4040913409⟩
private def s91 : State := ⟨2037639019998800574, 2037639019998804315, 9170, 2307141377⟩
private def s92 : State := ⟨1379837656627720336, 1379837656627722896, 9272, 3149261825⟩
private def s93 : State := ⟨3737564779553543073, 3737564779553550075, 9372, 2893064449⟩
private def s94 : State := ⟨2530984426729568004, 2530984426729572796, 9474, 2159306241⟩
private def s95 : State := ⟨1713918700056027083, 1713918700056030363, 9576, 1568744193⟩
private def s96 : State := ⟨1160622435831214689, 1160622435831216933, 9678, 1742135297⟩
private def s97 : State := ⟨3143776746261646824, 3143776746261652970, 9778, 3300236545⟩
private def s98 : State := ⟨2128886174610527217, 2128886174610531417, 9880, 2568837633⟩
private def s99 : State := ⟨1441627924068449996, 1441627924068452868, 9982, 168695553⟩
private def s100 : State := ⟨3904936010651908533, 3904936010651916381, 10082, 1015534593⟩
private def s101 : State := ⟨2644323995239500233, 2644323995239505600, 10184, 1435144449⟩
private def s102 : State := ⟨1790669391950430399, 1790669391950434066, 10286, 2048282113⟩
private def s103 : State := ⟨1212596065021036533, 1212596065021039041, 10388, 3475704577⟩
private def s104 : State := ⟨3284557659865792606, 3284557659865799467, 10488, 2043201537⟩
private def s105 : State := ⟨2224219452006033909, 2224219452006038602, 10590, 2666497281⟩
private def s106 : State := ⟨1506185210608896105, 1506185210608899313, 10692, 1671381505⟩
private def s107 : State := ⟨4079802263415886059, 4079802263415894822, 10792, 3973578497⟩
private def s108 : State := ⟨2762739003034776651, 2762739003034782637, 10894, 1603910657⟩
private def s109 : State := ⟨1870857043081043136, 1870857043081047226, 10996, 3773069569⟩
private def s110 : State := ⟨1266897116159432471, 1266897116159435265, 11098, 2511877633⟩
private def s111 : State := ⟨3431642858804062577, 3431642858804070212, 11198, 2736059137⟩
private def s112 : State := ⟨2323821832131108251, 2323821832131113469, 11300, 771403777⟩
private def s113 : State := ⟨1573633425644750154, 1573633425644753716, 11402, 1533635841⟩
private def s114 : State := ⟨4262499171092595555, 4262499171092605284, 11502, 1348545025⟩
private def s115 : State := ⟨2886456732469458457, 2886456732469465102, 11604, 836888321⟩
private def s116 : State := ⟨1954635563314992214, 1954635563314996752, 11706, 619422721⟩
private def s117 : State := ⟨1323629813119377021, 1323629813119380120, 11808, 1316905217⟩
private def s118 : State := ⟨3585314654169321246, 3585314654169329718, 11908, 3550092801⟩
private def s119 : State := ⟨2427884488924310964, 2427884488924316748, 12010, 3644775169⟩
private def s120 : State := ⟨1644102027336561140, 1644102027336565083, 12112, 2221709313⟩
private def s121 : State := ⟨4453377396862571076, 4453377396862581837, 12212, 4196619521⟩
private def s122 : State := ⟨3015714643788733742, 3015714643788741087, 12314, 1600328193⟩
private def s123 : State := ⟨2042165754730097466, 2042165754730102484, 12416, 3643526913⟩
private def s124 : State := ⟨1382903047004771367, 1382903047004774790, 12518, 2357038081⟩
private def s125 : State := ⟨3745867999177835004, 3745867999177844358, 12618, 2656585985⟩
private def s126 : State := ⟨2536607157250725285, 2536607157250731672, 12720, 867960321⟩
private def s127 : State := ⟨1717726271087998876, 1717726271088003238, 12822, 1906885377⟩
private def s128 : State := ⟨1163200826723141485, 1163200826723144462, 12924, 2099150849⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block0 : Span 0 64 s0 s1 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block1 : Span 64 128 s1 s2 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block2 : Span 128 192 s2 s3 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block3 : Span 192 256 s3 s4 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block4 : Span 256 320 s4 s5 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block5 : Span 320 384 s5 s6 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block6 : Span 384 448 s6 s7 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block7 : Span 448 512 s7 s8 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block8 : Span 512 576 s8 s9 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block9 : Span 576 640 s9 s10 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block10 : Span 640 704 s10 s11 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block11 : Span 704 768 s11 s12 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block12 : Span 768 832 s12 s13 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block13 : Span 832 896 s13 s14 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block14 : Span 896 960 s14 s15 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block15 : Span 960 1024 s15 s16 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block16 : Span 1024 1088 s16 s17 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block17 : Span 1088 1152 s17 s18 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block18 : Span 1152 1216 s18 s19 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block19 : Span 1216 1280 s19 s20 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block20 : Span 1280 1344 s20 s21 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block21 : Span 1344 1408 s21 s22 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block22 : Span 1408 1472 s22 s23 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block23 : Span 1472 1536 s23 s24 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block24 : Span 1536 1600 s24 s25 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block25 : Span 1600 1664 s25 s26 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block26 : Span 1664 1728 s26 s27 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block27 : Span 1728 1792 s27 s28 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block28 : Span 1792 1856 s28 s29 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block29 : Span 1856 1920 s29 s30 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block30 : Span 1920 1984 s30 s31 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block31 : Span 1984 2048 s31 s32 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block32 : Span 2048 2112 s32 s33 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block33 : Span 2112 2176 s33 s34 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block34 : Span 2176 2240 s34 s35 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block35 : Span 2240 2304 s35 s36 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block36 : Span 2304 2368 s36 s37 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block37 : Span 2368 2432 s37 s38 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block38 : Span 2432 2496 s38 s39 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block39 : Span 2496 2560 s39 s40 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block40 : Span 2560 2624 s40 s41 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block41 : Span 2624 2688 s41 s42 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block42 : Span 2688 2752 s42 s43 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block43 : Span 2752 2816 s43 s44 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block44 : Span 2816 2880 s44 s45 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block45 : Span 2880 2944 s45 s46 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block46 : Span 2944 3008 s46 s47 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block47 : Span 3008 3072 s47 s48 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block48 : Span 3072 3136 s48 s49 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block49 : Span 3136 3200 s49 s50 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block50 : Span 3200 3264 s50 s51 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block51 : Span 3264 3328 s51 s52 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block52 : Span 3328 3392 s52 s53 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block53 : Span 3392 3456 s53 s54 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block54 : Span 3456 3520 s54 s55 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block55 : Span 3520 3584 s55 s56 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block56 : Span 3584 3648 s56 s57 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block57 : Span 3648 3712 s57 s58 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block58 : Span 3712 3776 s58 s59 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block59 : Span 3776 3840 s59 s60 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block60 : Span 3840 3904 s60 s61 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block61 : Span 3904 3968 s61 s62 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block62 : Span 3968 4032 s62 s63 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block63 : Span 4032 4096 s63 s64 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block64 : Span 4096 4160 s64 s65 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block65 : Span 4160 4224 s65 s66 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block66 : Span 4224 4288 s66 s67 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block67 : Span 4288 4352 s67 s68 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block68 : Span 4352 4416 s68 s69 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block69 : Span 4416 4480 s69 s70 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block70 : Span 4480 4544 s70 s71 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block71 : Span 4544 4608 s71 s72 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block72 : Span 4608 4672 s72 s73 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block73 : Span 4672 4736 s73 s74 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block74 : Span 4736 4800 s74 s75 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block75 : Span 4800 4864 s75 s76 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block76 : Span 4864 4928 s76 s77 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block77 : Span 4928 4992 s77 s78 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block78 : Span 4992 5056 s78 s79 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block79 : Span 5056 5120 s79 s80 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block80 : Span 5120 5184 s80 s81 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block81 : Span 5184 5248 s81 s82 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block82 : Span 5248 5312 s82 s83 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block83 : Span 5312 5376 s83 s84 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block84 : Span 5376 5440 s84 s85 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block85 : Span 5440 5504 s85 s86 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block86 : Span 5504 5568 s86 s87 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block87 : Span 5568 5632 s87 s88 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block88 : Span 5632 5696 s88 s89 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block89 : Span 5696 5760 s89 s90 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block90 : Span 5760 5824 s90 s91 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block91 : Span 5824 5888 s91 s92 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block92 : Span 5888 5952 s92 s93 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block93 : Span 5952 6016 s93 s94 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block94 : Span 6016 6080 s94 s95 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block95 : Span 6080 6144 s95 s96 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block96 : Span 6144 6208 s96 s97 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block97 : Span 6208 6272 s97 s98 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block98 : Span 6272 6336 s98 s99 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block99 : Span 6336 6400 s99 s100 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block100 : Span 6400 6464 s100 s101 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block101 : Span 6464 6528 s101 s102 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block102 : Span 6528 6592 s102 s103 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block103 : Span 6592 6656 s103 s104 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block104 : Span 6656 6720 s104 s105 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block105 : Span 6720 6784 s105 s106 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block106 : Span 6784 6848 s106 s107 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block107 : Span 6848 6912 s107 s108 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block108 : Span 6912 6976 s108 s109 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block109 : Span 6976 7040 s109 s110 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block110 : Span 7040 7104 s110 s111 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block111 : Span 7104 7168 s111 s112 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block112 : Span 7168 7232 s112 s113 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block113 : Span 7232 7296 s113 s114 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block114 : Span 7296 7360 s114 s115 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block115 : Span 7360 7424 s115 s116 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block116 : Span 7424 7488 s116 s117 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block117 : Span 7488 7552 s117 s118 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block118 : Span 7552 7616 s118 s119 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block119 : Span 7616 7680 s119 s120 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block120 : Span 7680 7744 s120 s121 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block121 : Span 7744 7808 s121 s122 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block122 : Span 7808 7872 s122 s123 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block123 : Span 7872 7936 s123 s124 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block124 : Span 7936 8000 s124 s125 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block125 : Span 8000 8064 s125 s126 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block126 : Span 8064 8128 s126 s127 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block127 : Span 8128 8192 s127 s128 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked : Span 0 8192 s0 s128 :=
  composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block0) (block1)) (composeSpan (block2) (block3))) (composeSpan (composeSpan (block4) (block5)) (composeSpan (block6) (block7)))) (composeSpan (composeSpan (composeSpan (block8) (block9)) (composeSpan (block10) (block11))) (composeSpan (composeSpan (block12) (block13)) (composeSpan (block14) (block15))))) (composeSpan (composeSpan (composeSpan (composeSpan (block16) (block17)) (composeSpan (block18) (block19))) (composeSpan (composeSpan (block20) (block21)) (composeSpan (block22) (block23)))) (composeSpan (composeSpan (composeSpan (block24) (block25)) (composeSpan (block26) (block27))) (composeSpan (composeSpan (block28) (block29)) (composeSpan (block30) (block31)))))) (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block32) (block33)) (composeSpan (block34) (block35))) (composeSpan (composeSpan (block36) (block37)) (composeSpan (block38) (block39)))) (composeSpan (composeSpan (composeSpan (block40) (block41)) (composeSpan (block42) (block43))) (composeSpan (composeSpan (block44) (block45)) (composeSpan (block46) (block47))))) (composeSpan (composeSpan (composeSpan (composeSpan (block48) (block49)) (composeSpan (block50) (block51))) (composeSpan (composeSpan (block52) (block53)) (composeSpan (block54) (block55)))) (composeSpan (composeSpan (composeSpan (block56) (block57)) (composeSpan (block58) (block59))) (composeSpan (composeSpan (block60) (block61)) (composeSpan (block62) (block63))))))) (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block64) (block65)) (composeSpan (block66) (block67))) (composeSpan (composeSpan (block68) (block69)) (composeSpan (block70) (block71)))) (composeSpan (composeSpan (composeSpan (block72) (block73)) (composeSpan (block74) (block75))) (composeSpan (composeSpan (block76) (block77)) (composeSpan (block78) (block79))))) (composeSpan (composeSpan (composeSpan (composeSpan (block80) (block81)) (composeSpan (block82) (block83))) (composeSpan (composeSpan (block84) (block85)) (composeSpan (block86) (block87)))) (composeSpan (composeSpan (composeSpan (block88) (block89)) (composeSpan (block90) (block91))) (composeSpan (composeSpan (block92) (block93)) (composeSpan (block94) (block95)))))) (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block96) (block97)) (composeSpan (block98) (block99))) (composeSpan (composeSpan (block100) (block101)) (composeSpan (block102) (block103)))) (composeSpan (composeSpan (composeSpan (block104) (block105)) (composeSpan (block106) (block107))) (composeSpan (composeSpan (block108) (block109)) (composeSpan (block110) (block111))))) (composeSpan (composeSpan (composeSpan (composeSpan (block112) (block113)) (composeSpan (block114) (block115))) (composeSpan (composeSpan (block116) (block117)) (composeSpan (block118) (block119)))) (composeSpan (composeSpan (composeSpan (block120) (block121)) (composeSpan (block122) (block123))) (composeSpan (composeSpan (block124) (block125)) (composeSpan (block126) (block127)))))))

theorem bounded : OMA.R_oeis_a367857_R1_H1_R1_H2_R1.H1 := by
  intro n hn hb
  exact checked.2 initialValid n (Nat.zero_le _) hb hn

end OMA.P_a367857_binary_cert

theorem OMA.solution : OMA.R_oeis_a367857_R1_H1_R1_H2_R1.H1 := OMA.P_a367857_binary_cert.bounded
