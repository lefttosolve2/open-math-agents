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

private def s0 : State := ⟨1163200826723141485, 1163200826723144462, 12924, 2099150849⟩
private def s1 : State := ⟨3150760830903270195, 3150760830903278319, 13024, 2065513729⟩
private def s2 : State := ⟨2133615620253746648, 2133615620253752193, 13126, 2426731009⟩
private def s3 : State := ⟨1444830585152890712, 1444830585152894496, 13228, 3803559681⟩
private def s4 : State := ⟨3913611055293976827, 3913611055293987150, 13328, 2521789441⟩
private def s5 : State := ⟨2650198516267302018, 2650198516267309052, 13430, 3497144577⟩
private def s6 : State := ⟨1794647469151178667, 1794647469151183469, 13532, 3055414785⟩
private def s7 : State := ⟨1215289918382054269, 1215289918382057544, 13634, 1817357057⟩
private def s8 : State := ⟨3291854497573518895, 3291854497573527833, 13734, 403728385⟩
private def s9 : State := ⟨2229160686122873583, 2229160686122879679, 13836, 3730253057⟩
private def s10 : State := ⟨1509531289496133462, 1509531289496137619, 13938, 3827753473⟩
private def s11 : State := ⟨4088865783706461972, 4088865783706473297, 14038, 1316986625⟩
private def s12 : State := ⟨2768876589955620667, 2768876589955628394, 14140, 1113676801⟩
private def s13 : State := ⟨1875013261857326355, 1875013261857331621, 14242, 3838580993⟩
private def s14 : State := ⟨1269711602494064081, 1269711602494067671, 14344, 1522521601⟩
private def s15 : State := ⟨3439266454917943643, 3439266454917953433, 14444, 3376190209⟩
private def s16 : State := ⟨2328984338783959863, 2328984338783966540, 14546, 1430409217⟩
private def s17 : State := ⟨1577129344702189475, 1577129344702194025, 14648, 600902913⟩
private def s18 : State := ⟨4271968563291376866, 4271968563291389274, 14748, 1508428289⟩
private def s19 : State := ⟨2892869165590837785, 2892869165590846248, 14850, 478775041⟩
private def s20 : State := ⟨1958977900993376104, 1958977900993381882, 14952, 2427667457⟩
private def s21 : State := ⟨1326570334471599165, 1326570334471603110, 15054, 3680895233⟩
private def s22 : State := ⟨3593279641200078783, 3593279641200089535, 15154, 564248065⟩
private def s23 : State := ⟨2433278176879696278, 2433278176879703599, 15256, 2288417537⟩
private def s24 : State := ⟨1647754496530513076, 1647754496530518063, 15358, 884226049⟩
private def s25 : State := ⟨4463270836248101778, 4463270836248115362, 15458, 1267397889⟩
private def s26 : State := ⟨3022414230950019609, 3022414230950028864, 15560, 4058690049⟩
private def s27 : State := ⟨2046702545868405808, 2046702545868412110, 15662, 1288924929⟩
private def s28 : State := ⟨1385975247326542038, 1385975247326546333, 15764, 2168794113⟩
private def s29 : State := ⟨3754189664892080049, 3754189664892091761, 15864, 3024087297⟩
private def s30 : State := ⟨2542242378997897112, 2542242378997905099, 15966, 180594177⟩
private def s31 : State := ⟨1721542300862595419, 1721542300862600862, 16068, 2849006337⟩
private def s32 : State := ⟨1165784945661835541, 1165784945661839251, 16170, 3060146177⟩
private def s33 : State := ⟨3157760431099024236, 3157760431099034339, 16270, 1434770689⟩
private def s34 : State := ⟨2138355572638171380, 2138355572638178264, 16372, 2888604161⟩
private def s35 : State := ⟨1448040361136987958, 1448040361136992649, 16474, 3747436289⟩
private def s36 : State := ⟨3922305372057108465, 3922305372057121257, 16574, 337056769⟩
private def s37 : State := ⟨2656086087888513769, 2656086087888522484, 16676, 1868157185⟩
private def s38 : State := ⟨1798634383884017597, 1798634383884023538, 16778, 371559937⟩
private def s39 : State := ⟨1217989756296494207, 1217989756296498256, 16880, 762989313⟩
private def s40 : State := ⟨3299167545634676792, 3299167545634687824, 16980, 3663202305⟩
private def s41 : State := ⟨2234112897481448736, 2234112897481456254, 17082, 1103021313⟩
private def s42 : State := ⟨1512884801894097622, 1512884801894102744, 17184, 2293137921⟩
private def s43 : State := ⟨4097949439139565318, 4097949439139579265, 17284, 3559341825⟩
private def s44 : State := ⟨2775027811886203036, 2775027811886212536, 17386, 1227422721⟩
private def s45 : State := ⟨1879178713917670590, 1879178713917677058, 17488, 213104897⟩
private def s46 : State := ⟨1272532341375352229, 1272532341375356632, 17590, 1137145345⟩
private def s47 : State := ⟨3446906987298242540, 3446906987298254531, 17690, 325333761⟩
private def s48 : State := ⟨2334158314248478626, 2334158314248486791, 17792, 2693394433⟩
private def s49 : State := ⟨1580633030149092183, 1580633030149097740, 17894, 272149761⟩
private def s50 : State := ⟨4281458992300962135, 4281458992300977276, 17994, 2272291329⟩
private def s51 : State := ⟨2899295844308928681, 2899295844308938992, 18096, 724641537⟩
private def s52 : State := ⟨1963329885429890777, 1963329885429897800, 18198, 544924673⟩
private def s53 : State := ⟨1329517388364670102, 1329517388364674888, 18300, 2353897729⟩
private def s54 : State := ⟨3601262322917222169, 3601262322917235207, 18400, 2477350401⟩
private def s55 : State := ⟨2438683847229587079, 2438683847229595956, 18502, 1536039681⟩
private def s56 : State := ⟨1651415079899249140, 1651415079899255191, 18604, 150722561⟩
private def s57 : State := ⟨4473186254490161451, 4473186254490177930, 18704, 3237123329⟩
private def s58 : State := ⟨3029128701637578099, 3029128701637589319, 18806, 2826064385⟩
private def s59 : State := ⟨2051249415754624260, 2051249415754631899, 18908, 3833270017⟩
private def s60 : State := ⟨1389054272721724404, 1389054272721729607, 19010, 2584529921⟩
private def s61 : State := ⟨3762529817675350128, 3762529817675364288, 19110, 3995568385⟩
private def s62 : State := ⟨2547890119721075516, 2547890119721085151, 19212, 97207809⟩
private def s63 : State := ⟨1725366808171410119, 1725366808171416679, 19314, 100139777⟩
private def s64 : State := ⟨1168374805372489086, 1168374805372493552, 19416, 330153985⟩
private def s65 : State := ⟨3164775581317623473, 3164775581317635635, 19516, 1408007425⟩
private def s66 : State := ⟨2143106055105143922, 2143106055105152204, 19618, 3954457089⟩
private def s67 : State := ⟨1451257267826909078, 1451257267826914722, 19720, 325377⟩
private def s68 : State := ⟨3931019003755451985, 3931019003755467351, 19820, 3051271169⟩
private def s69 : State := ⟨2661986739095795036, 2661986739095805495, 19922, 843149569⟩
private def s70 : State := ⟨1802630155782043631, 1802630155782050746, 20024, 2586652161⟩
private def s71 : State := ⟨1220695592059393166, 1220695592059398009, 20126, 312601345⟩
private def s72 : State := ⟨3306496840061518269, 3306496840061531443, 20226, 3231688705⟩
private def s73 : State := ⟨2239076110468346436, 2239076110468355409, 20328, 3374736641⟩
private def s74 : State := ⟨1516245764316769143, 1516245764316775250, 20430, 1362502145⟩
private def s75 : State := ⟨4107053274446597523, 4107053274446614137, 20530, 2110709505⟩
private def s76 : State := ⟨2781192699117498501, 2781192699117509805, 20632, 1945148417⟩
private def s77 : State := ⟨1883353419774358542, 1883353419774366233, 20734, 1486575873⟩
private def s78 : State := ⟨1275359346693696453, 1275359346693701685, 20836, 1355748865⟩
private def s79 : State := ⟨3454564493569869573, 3454564493569883817, 20936, 2173424385⟩
private def s80 : State := ⟨2339343784003303078, 2339343784003312771, 21038, 265392129⟩
private def s81 : State := ⟨1584144499238948491, 1584144499238955086, 21140, 547376385⟩
private def s82 : State := ⟨4290970504855861782, 4290970504855879737, 21240, 3640134145⟩
private def s83 : State := ⟨2905736800271160690, 2905736800271172908, 21342, 1574487809⟩
private def s84 : State := ⟨1967691538055375832, 1967691538055384141, 21444, 3561128961⟩
private def s85 : State := ⟨1332470989311012890, 1332470989311018541, 21546, 1630880001⟩
private def s86 : State := ⟨3609262738630536198, 3609262738630551576, 21646, 699465217⟩
private def s87 : State := ⟨2444101526593576350, 2444101526593586813, 21748, 1387641601⟩
private def s88 : State := ⟨1655083795468885083, 1655083795468892202, 21850, 21198849⟩
private def s89 : State := ⟨4483123700416070478, 4483123700416089858, 21950, 1515861249⟩
private def s90 : State := ⟨3035858088916036820, 3035858088916050001, 22052, 2197418497⟩
private def s91 : State := ⟨2055806386779283147, 2055806386779292121, 22154, 2686627585⟩
private def s92 : State := ⟨1392140138352619834, 1392140138352625940, 22256, 3604245505⟩
private def s93 : State := ⟨3770888498597754681, 3770888498597771289, 22356, 1276061953⟩
private def s94 : State := ⟨2553550407231900819, 2553550407231912113, 22458, 617801217⟩
private def s95 : State := ⟨1729199811847783049, 1729199811847790733, 22560, 2250220289⟩
private def s96 : State := ⟨1170970418608564127, 1170970418608569354, 22662, 2499108865⟩
private def s97 : State := ⟨3171806316104356777, 3171806316104370998, 22762, 1985223937⟩
private def s98 : State := ⟨2147867091047860986, 2147867091047870663, 22864, 1329322497⟩
private def s99 : State := ⟨1454481321063935790, 1454481321063942375, 22966, 1152161537⟩
private def s100 : State := ⟨3939751993298270169, 3939751993298288091, 23066, 2074498049⟩
private def s101 : State := ⟨2667900498946214330, 2667900498946226530, 23168, 422121729⟩
private def s102 : State := ⟨1806634804521969337, 1806634804521977641, 23270, 1110756865⟩
private def s103 : State := ⟨1223407438995323696, 1223407438995329344, 23372, 466193153⟩
private def s104 : State := ⟨3313842416946298658, 3313842416946314024, 23472, 3404154881⟩
private def s105 : State := ⟨2244050349524330006, 2244050349524340461, 23574, 1955464449⟩
private def s106 : State := ⟨1519614193314815367, 1519614193314822479, 23676, 1035846145⟩
private def s107 : State := ⟨4116177334458333447, 4116177334458352794, 23776, 1266056961⟩
private def s108 : State := ⟨2787371282007775017, 2787371282007788171, 23878, 3266853889⟩
private def s109 : State := ⟨1887537399985242161, 1887537399985251105, 23980, 3364026625⟩
private def s110 : State := ⟨1278192632370354629, 1278192632370360712, 24082, 2178332161⟩
private def s111 : State := ⟨3462239011441321023, 3462239011441337571, 24182, 330527489⟩
private def s112 : State := ⟨2344540773583674075, 2344540773583685322, 24284, 2736336897⟩
private def s113 : State := ⟨1587663769263578277, 1587663769263585925, 24386, 1426582785⟩
private def s114 : State := ⟨4300503147794409753, 4300503147794430561, 24486, 1316989441⟩
private def s115 : State := ⟨2912192065195270044, 2912192065195284200, 24588, 3028313857⟩
private def s116 : State := ⟨1972062880348280789, 1972062880348290417, 24690, 2886345729⟩
private def s117 : State := ⟨1335431151855290808, 1335431151855297357, 24792, 1511842049⟩
private def s118 : State := ⟨3617280927737134674, 3617280927737152485, 24892, 3820527105⟩
private def s119 : State := ⟨2449531241650394058, 2449531241650406163, 24994, 1843223297⟩
private def s120 : State := ⟨1658760661305582693, 1658760661305590927, 25096, 495654913⟩
private def s121 : State := ⟨4493083222961621931, 4493083222961644338, 25196, 398578945⟩
private def s122 : State := ⟨3042602425923478278, 3042602425923493514, 25298, 2172752385⟩
private def s123 : State := ⟨2060373481382654609, 2060373481382664966, 25400, 2143964929⟩
private def s124 : State := ⟨1395232859415213588, 1395232859415220628, 25502, 932973569⟩
private def s125 : State := ⟨3779265748820642676, 3779265748820661816, 25602, 3455502593⟩
private def s126 : State := ⟨2559223269403798484, 2559223269403811491, 25704, 1742374401⟩
private def s127 : State := ⟨1733041330766893620, 1733041330766902466, 25806, 709313281⟩
private def s128 : State := ⟨1173571798151855214, 1173571798151861231, 25908, 977076225⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block0 : Span 8192 8256 s0 s1 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block1 : Span 8256 8320 s1 s2 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block2 : Span 8320 8384 s2 s3 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block3 : Span 8384 8448 s3 s4 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block4 : Span 8448 8512 s4 s5 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block5 : Span 8512 8576 s5 s6 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block6 : Span 8576 8640 s6 s7 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block7 : Span 8640 8704 s7 s8 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block8 : Span 8704 8768 s8 s9 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block9 : Span 8768 8832 s9 s10 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block10 : Span 8832 8896 s10 s11 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block11 : Span 8896 8960 s11 s12 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block12 : Span 8960 9024 s12 s13 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block13 : Span 9024 9088 s13 s14 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block14 : Span 9088 9152 s14 s15 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block15 : Span 9152 9216 s15 s16 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block16 : Span 9216 9280 s16 s17 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block17 : Span 9280 9344 s17 s18 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block18 : Span 9344 9408 s18 s19 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block19 : Span 9408 9472 s19 s20 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block20 : Span 9472 9536 s20 s21 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block21 : Span 9536 9600 s21 s22 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block22 : Span 9600 9664 s22 s23 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block23 : Span 9664 9728 s23 s24 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block24 : Span 9728 9792 s24 s25 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block25 : Span 9792 9856 s25 s26 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block26 : Span 9856 9920 s26 s27 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block27 : Span 9920 9984 s27 s28 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block28 : Span 9984 10048 s28 s29 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block29 : Span 10048 10112 s29 s30 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block30 : Span 10112 10176 s30 s31 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block31 : Span 10176 10240 s31 s32 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block32 : Span 10240 10304 s32 s33 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block33 : Span 10304 10368 s33 s34 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block34 : Span 10368 10432 s34 s35 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block35 : Span 10432 10496 s35 s36 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block36 : Span 10496 10560 s36 s37 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block37 : Span 10560 10624 s37 s38 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block38 : Span 10624 10688 s38 s39 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block39 : Span 10688 10752 s39 s40 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block40 : Span 10752 10816 s40 s41 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block41 : Span 10816 10880 s41 s42 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block42 : Span 10880 10944 s42 s43 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block43 : Span 10944 11008 s43 s44 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block44 : Span 11008 11072 s44 s45 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block45 : Span 11072 11136 s45 s46 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block46 : Span 11136 11200 s46 s47 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block47 : Span 11200 11264 s47 s48 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block48 : Span 11264 11328 s48 s49 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block49 : Span 11328 11392 s49 s50 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block50 : Span 11392 11456 s50 s51 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block51 : Span 11456 11520 s51 s52 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block52 : Span 11520 11584 s52 s53 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block53 : Span 11584 11648 s53 s54 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block54 : Span 11648 11712 s54 s55 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block55 : Span 11712 11776 s55 s56 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block56 : Span 11776 11840 s56 s57 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block57 : Span 11840 11904 s57 s58 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block58 : Span 11904 11968 s58 s59 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block59 : Span 11968 12032 s59 s60 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block60 : Span 12032 12096 s60 s61 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block61 : Span 12096 12160 s61 s62 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block62 : Span 12160 12224 s62 s63 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block63 : Span 12224 12288 s63 s64 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block64 : Span 12288 12352 s64 s65 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block65 : Span 12352 12416 s65 s66 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block66 : Span 12416 12480 s66 s67 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block67 : Span 12480 12544 s67 s68 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block68 : Span 12544 12608 s68 s69 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block69 : Span 12608 12672 s69 s70 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block70 : Span 12672 12736 s70 s71 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block71 : Span 12736 12800 s71 s72 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block72 : Span 12800 12864 s72 s73 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block73 : Span 12864 12928 s73 s74 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block74 : Span 12928 12992 s74 s75 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block75 : Span 12992 13056 s75 s76 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block76 : Span 13056 13120 s76 s77 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block77 : Span 13120 13184 s77 s78 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block78 : Span 13184 13248 s78 s79 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block79 : Span 13248 13312 s79 s80 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block80 : Span 13312 13376 s80 s81 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block81 : Span 13376 13440 s81 s82 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block82 : Span 13440 13504 s82 s83 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block83 : Span 13504 13568 s83 s84 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block84 : Span 13568 13632 s84 s85 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block85 : Span 13632 13696 s85 s86 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block86 : Span 13696 13760 s86 s87 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block87 : Span 13760 13824 s87 s88 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block88 : Span 13824 13888 s88 s89 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block89 : Span 13888 13952 s89 s90 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block90 : Span 13952 14016 s90 s91 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block91 : Span 14016 14080 s91 s92 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block92 : Span 14080 14144 s92 s93 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block93 : Span 14144 14208 s93 s94 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block94 : Span 14208 14272 s94 s95 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block95 : Span 14272 14336 s95 s96 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block96 : Span 14336 14400 s96 s97 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block97 : Span 14400 14464 s97 s98 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block98 : Span 14464 14528 s98 s99 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block99 : Span 14528 14592 s99 s100 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block100 : Span 14592 14656 s100 s101 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block101 : Span 14656 14720 s101 s102 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block102 : Span 14720 14784 s102 s103 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block103 : Span 14784 14848 s103 s104 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block104 : Span 14848 14912 s104 s105 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block105 : Span 14912 14976 s105 s106 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block106 : Span 14976 15040 s106 s107 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block107 : Span 15040 15104 s107 s108 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block108 : Span 15104 15168 s108 s109 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block109 : Span 15168 15232 s109 s110 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block110 : Span 15232 15296 s110 s111 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block111 : Span 15296 15360 s111 s112 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block112 : Span 15360 15424 s112 s113 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block113 : Span 15424 15488 s113 s114 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block114 : Span 15488 15552 s114 s115 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block115 : Span 15552 15616 s115 s116 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block116 : Span 15616 15680 s116 s117 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block117 : Span 15680 15744 s117 s118 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block118 : Span 15744 15808 s118 s119 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block119 : Span 15808 15872 s119 s120 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block120 : Span 15872 15936 s120 s121 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block121 : Span 15936 16000 s121 s122 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block122 : Span 16000 16064 s122 s123 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block123 : Span 16064 16128 s123 s124 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block124 : Span 16128 16192 s124 s125 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block125 : Span 16192 16256 s125 s126 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block126 : Span 16256 16320 s126 s127 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block127 : Span 16320 16384 s127 s128 :=
  fromScan (k := 64) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked : Span 8192 16384 s0 s128 :=
  composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block0) (block1)) (composeSpan (block2) (block3))) (composeSpan (composeSpan (block4) (block5)) (composeSpan (block6) (block7)))) (composeSpan (composeSpan (composeSpan (block8) (block9)) (composeSpan (block10) (block11))) (composeSpan (composeSpan (block12) (block13)) (composeSpan (block14) (block15))))) (composeSpan (composeSpan (composeSpan (composeSpan (block16) (block17)) (composeSpan (block18) (block19))) (composeSpan (composeSpan (block20) (block21)) (composeSpan (block22) (block23)))) (composeSpan (composeSpan (composeSpan (block24) (block25)) (composeSpan (block26) (block27))) (composeSpan (composeSpan (block28) (block29)) (composeSpan (block30) (block31)))))) (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block32) (block33)) (composeSpan (block34) (block35))) (composeSpan (composeSpan (block36) (block37)) (composeSpan (block38) (block39)))) (composeSpan (composeSpan (composeSpan (block40) (block41)) (composeSpan (block42) (block43))) (composeSpan (composeSpan (block44) (block45)) (composeSpan (block46) (block47))))) (composeSpan (composeSpan (composeSpan (composeSpan (block48) (block49)) (composeSpan (block50) (block51))) (composeSpan (composeSpan (block52) (block53)) (composeSpan (block54) (block55)))) (composeSpan (composeSpan (composeSpan (block56) (block57)) (composeSpan (block58) (block59))) (composeSpan (composeSpan (block60) (block61)) (composeSpan (block62) (block63))))))) (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block64) (block65)) (composeSpan (block66) (block67))) (composeSpan (composeSpan (block68) (block69)) (composeSpan (block70) (block71)))) (composeSpan (composeSpan (composeSpan (block72) (block73)) (composeSpan (block74) (block75))) (composeSpan (composeSpan (block76) (block77)) (composeSpan (block78) (block79))))) (composeSpan (composeSpan (composeSpan (composeSpan (block80) (block81)) (composeSpan (block82) (block83))) (composeSpan (composeSpan (block84) (block85)) (composeSpan (block86) (block87)))) (composeSpan (composeSpan (composeSpan (block88) (block89)) (composeSpan (block90) (block91))) (composeSpan (composeSpan (block92) (block93)) (composeSpan (block94) (block95)))))) (composeSpan (composeSpan (composeSpan (composeSpan (composeSpan (block96) (block97)) (composeSpan (block98) (block99))) (composeSpan (composeSpan (block100) (block101)) (composeSpan (block102) (block103)))) (composeSpan (composeSpan (composeSpan (block104) (block105)) (composeSpan (block106) (block107))) (composeSpan (composeSpan (block108) (block109)) (composeSpan (block110) (block111))))) (composeSpan (composeSpan (composeSpan (composeSpan (block112) (block113)) (composeSpan (block114) (block115))) (composeSpan (composeSpan (block116) (block117)) (composeSpan (block118) (block119)))) (composeSpan (composeSpan (composeSpan (block120) (block121)) (composeSpan (block122) (block123))) (composeSpan (composeSpan (block124) (block125)) (composeSpan (block126) (block127)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem midValid : Valid 8192 s0 := by
  unfold Valid
  decide +kernel

theorem bounded : OMA.R_oeis_a367857_R1_H1_R1_H2_R1.H2 := by
  intro n hn hb
  exact checked.2 midValid n hn (by omega) (by omega)

end OMA.P_a367857_binary_cert

theorem OMA.solution : OMA.R_oeis_a367857_R1_H1_R1_H2_R1.H2 := OMA.P_a367857_binary_cert.bounded
