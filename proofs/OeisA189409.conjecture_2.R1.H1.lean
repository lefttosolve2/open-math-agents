import OMAReductions.R_OeisA189409_conjecture_2_R1
import Mathlib

/-! Step H1 of reduction OeisA189409.conjecture_2.R1. The witness n = 248 covers every M <= 16:
a 248 = P^2 + 1 with P the product of the first 248 primes (up to 1571), and N - 1 = P^2 is fully factored,
so Lucas' test (Mathlib `lucas_primality`) with base 14 proves a 248 prime. The kernel checks the modular
powers with a verified binary exponentiation, split into chunks of 20 prime factors. The first 248 primes
are identified via `Nat.nth_count`: below 1572, primality agrees with a bitmask, checked by trial division. -/

namespace OMA.A189409H1

/-- `a ^ e % m` by binary exponentiation, structural recursion on a fuel bound. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux f a (e / 2) m
      let h2 := h ^ 2 % m
      if e % 2 = 1 then h2 * a % m else h2

theorem powModAux_eq : ∀ (f a e m : ℕ), e < 2 ^ f → powModAux f a e m = a ^ e % m
  | 0, a, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powModAux]
  | f + 1, a, e, m, h => by
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [he, if_false]
      have ih := powModAux_eq f a (e / 2) m (by rw [pow_succ] at h; omega)
      rw [ih, pow_two]
      have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · have : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
          rw [← pow_add]; congr 1; omega
        simp only [h0, show (0 : ℕ) ≠ 1 by norm_num, if_false]
        rw [this, Nat.mul_mod]
        simp [Nat.mod_mod]
      · have : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        simp only [h1, if_true]
        rw [this, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2))]
        simp

def powMod (a e m : ℕ) : ℕ := powModAux 4500 a e m

theorem powMod_eq {a e m : ℕ} (h : e < 2 ^ 4500) : powMod a e m = a ^ e % m := powModAux_eq 4500 a e m h

/-- Trial division for small numbers. -/
def primeB (p : ℕ) : Bool :=
  let B := 2 ^ (Nat.log2 p / 2 + 1)
  2 ≤ p && p < B * B && (List.range B).all (fun d => d < 2 || p < d * d || p % d != 0)

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hB⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hlt : m < 2 ^ (Nat.log2 p / 2 + 1) := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  rcases hall m hlt with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-- Lucas' test with a fully factored `p - 1`, phrased with `powMod`. -/
theorem lucas_of {p a : ℕ} (hp3 : 3 ≤ p) (hbig : p < 2 ^ 4500) (hpow : powMod a (p - 1) p = 1)
    (hall : ∀ q : ℕ, q.Prime → q ∣ p - 1 → powMod a ((p - 1) / q) p ≠ 1) : p.Prime := by
  rw [powMod_eq (by omega)] at hpow
  apply lucas_primality p (a : ZMod p)
  · have : ((a ^ (p - 1) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [hpow]
    simpa [ZMod.natCast_mod, Nat.cast_pow] using this
  · intro q hq hqd
    have hne := hall q hq hqd
    rw [powMod_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hne
    intro heq
    apply hne
    have h1 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa [Nat.cast_pow] using heq
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1]; exact Nat.mod_eq_of_lt (by omega)

def qs0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

def qs1 : List ℕ := [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

def qs2 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

def qs3 : List ℕ := [283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

def qs4 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def qs5 : List ℕ := [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659]

def qs6 : List ℕ := [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]

def qs7 : List ℕ := [811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]

def qs8 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069]

def qs9 : List ℕ := [1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

def qs10 : List ℕ := [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373]

def qs11 : List ℕ := [1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511]

def qs12 : List ℕ := [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571]

/-- The first 248 primes. -/
def L : List ℕ := qs0 ++ qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8 ++ qs9 ++ qs10 ++ qs11 ++ qs12

/-- The product of the first 248 primes. -/
def P : ℕ := 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670

/-- `a 248 = P ^ 2 + 1`. -/
def N : ℕ := 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188901

/-- Bit `n` is set exactly when `n` is one of the first 248 primes. -/
def M : ℕ := 88014366041982311139964114622574397499402004856343811569482051681131245989223776268472927492221812954910515564815787516247844672245241989828265120120107173032242229404614108689506212312225800846658719437136453990324644612196241512625942255383567685462449252044457773998060917975118702649144301787277702641850218858128450565040288880410438207624027445543687315178553605924042321074415514614627133007599671590770144433764113654668288730912903497581338943702391104631976110252

theorem L_prod : L.prod = P := by decide +kernel

theorem N_eq : N = P ^ 2 + 1 := by decide +kernel

theorem N_big : N < 2 ^ 4500 := by decide +kernel

theorem L_primeB : L.all primeB = true := by decide +kernel

theorem L_prime : ∀ q ∈ L, q.Prime := fun q hq => primeB_spec (List.all_eq_true.mp L_primeB q hq)

theorem fermat : powMod 14 (N - 1) N = 1 := by decide +kernel

theorem P_big : P < 2 ^ 4500 := by decide +kernel

/-- `B = 14 ^ P % N`, so that `14 ^ ((N - 1) / q) = B ^ (P / q)` modulo `N` for every `q ∣ P`. -/
def B : ℕ := 9215602513205380375366581130179512853582960130106698293774770655880042033181143775569741614006524248168283081023565637668354094598630302299849544161925844228953257344572330953358548432561127977936573970437069370049513088607625370714544096849218451453120562834762492178043606297075701880383742790993363546665778816720428011578962135896034608619079878039158065933951063089812305109810973458113957242065603075437154352267627516110276640798777828671539600590026346090422670848972061771559799102532685269424958159917886670021225294064597052883131057168650940759409931626589512159899735792341838004199546905951708347925327735263387108209275114802844590638494471085818743094562620735681164596861851012832404230913145728443234238475870179559523603778947756972334891985571205471140471389739186066456191265148683096482522625619101400836217211672769640216822677562533555994389006964691838646170980862470665928446040317189144735454602544775504798738912639318428104887166712171506464111612086967292243524126542718060929293826458117739986717035028821888024426044284268018134171416603277044881460474463265342918658524048600315080696458230247418003852774539916619711690157661224391083037217508812125170225602207901622423061559445776146733454923989899691379830100285636208555704876604663779429814511400085141130747527394680791079155626921236111

theorem B_eq : powMod 14 P N = B := by decide +kernel

theorem red (q : ℕ) (hq : q ∈ L) : powMod 14 ((N - 1) / q) N = powMod B (P / q) N := by
  have hd : q ∣ P := L_prod ▸ List.dvd_prod hq
  have hN1 : N - 1 = P ^ 2 := by rw [N_eq]; rfl
  have he : (N - 1) / q = P * (P / q) := by rw [hN1, pow_two, Nat.mul_div_assoc _ hd]
  have hlt1 : (N - 1) / q < 2 ^ 4500 := lt_of_le_of_lt (Nat.div_le_self _ _) (by have := N_big; omega)
  have hlt2 : P / q < 2 ^ 4500 := lt_of_le_of_lt (Nat.div_le_self _ _) P_big
  rw [powMod_eq hlt1, powMod_eq hlt2, he, pow_mul, Nat.pow_mod (14 ^ P), ← B_eq, powMod_eq P_big]

set_option maxRecDepth 100000 in
theorem lucas0 : (qs0.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas1 : (qs1.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas2 : (qs2.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas3 : (qs3.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas4 : (qs4.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas5 : (qs5.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas6 : (qs6.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas7 : (qs7.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas8 : (qs8.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas9 : (qs9.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas10 : (qs10.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas11 : (qs11.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lucas12 : (qs12.all fun q => powMod B (P / q) N != 1) = true := by decide +kernel

theorem lucasL (q : ℕ) (hq : q ∈ L) : powMod 14 ((N - 1) / q) N ≠ 1 := by
  rw [red q hq]
  have key : ∀ l : List ℕ, (l.all fun q => powMod B (P / q) N != 1) = true → q ∈ l →
      powMod B (P / q) N ≠ 1 := by
    intro l hl hql
    have := List.all_eq_true.mp hl q hql
    simpa using this
  simp only [L, List.mem_append] at hq
  rcases hq with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact key _ lucas0 h
  · exact key _ lucas1 h
  · exact key _ lucas2 h
  · exact key _ lucas3 h
  · exact key _ lucas4 h
  · exact key _ lucas5 h
  · exact key _ lucas6 h
  · exact key _ lucas7 h
  · exact key _ lucas8 h
  · exact key _ lucas9 h
  · exact key _ lucas10 h
  · exact key _ lucas11 h
  · exact key _ lucas12 h

theorem N_prime : N.Prime := by
  have hN1 : N - 1 = P ^ 2 := by rw [N_eq]; rfl
  apply lucas_of (by decide +kernel) N_big fermat
  intro q hq hqd
  apply lucasL
  rw [hN1] at hqd
  have hqP : q ∣ L.prod := by rw [L_prod]; exact hq.dvd_of_dvd_pow hqd
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hqP
  rwa [(Nat.prime_dvd_prime_iff_eq hq (L_prime a ha)).mp hqa]

/-- Below 1572, a number is prime exactly when its bit in `M` is set. -/
def good (n : ℕ) : Bool :=
  if M.testBit n then primeB n else (n < 2 || (List.range n).any (fun d => 2 ≤ d && n % d == 0))

theorem good_all : (List.range 1572).all good = true := by decide +kernel

theorem prime_iff (n : ℕ) (hn : n < 1572) : n.Prime ↔ M.testBit n = true := by
  have h := List.all_eq_true.mp good_all n (List.mem_range.mpr hn)
  unfold good at h
  by_cases hb : M.testBit n = true
  · rw [if_pos hb] at h
    exact ⟨fun _ => hb, fun _ => primeB_spec h⟩
  · rw [if_neg hb] at h
    refine ⟨fun hp => ?_, fun h' => absurd h' hb⟩
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      beq_iff_eq] at h
    rcases h with h | ⟨d, hd, h2, hmod⟩
    · exact absurd hp.two_le (by omega)
    · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) h2 hd hp

theorem count_eq : ∀ k, k ≤ 1572 → Nat.count Nat.Prime k = Nat.count (fun n => M.testBit n = true) k
  | 0, _ => by simp
  | k + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, count_eq k (by omega)]
    by_cases hk : k.Prime
    · rw [if_pos hk, if_pos ((prime_iff k (by omega)).mp hk)]
    · rw [if_neg hk, if_neg (fun h' => hk ((prime_iff k (by omega)).mpr h'))]

theorem cnt_all : ((List.range 248).all fun i =>
    Nat.count (fun n => M.testBit n = true) (L.getD i 0) == i && M.testBit (L.getD i 0) &&
      decide (L.getD i 0 < 1572)) = true := by decide +kernel

theorem nth_L (i : ℕ) (hi : i < 248) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have h := List.all_eq_true.mp cnt_all i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hb⟩, hlt⟩ := h
  have hp : (L.getD i 0).Prime := (prime_iff _ hlt).mpr hb
  have := Nat.nth_count hp
  rwa [count_eq _ hlt.le, hc] at this

theorem prod_L : (∏ i ∈ Finset.range 248, L.getD i 0) = P := by decide +kernel

theorem prim : (∏ i ∈ Finset.range 248, Nat.nth Nat.Prime i) = P := by
  rw [Finset.prod_congr rfl (fun i hi => nth_L i (Finset.mem_range.mp hi))]
  exact prod_L

end OMA.A189409H1

theorem OMA.solution : OMA.R_OeisA189409_conjecture_2_R1.H1 := by
  intro m hm
  refine ⟨248, by omega, le_refl _, ?_⟩
  have h : OeisA189409.a 248 = OMA.A189409H1.N := by
    unfold OeisA189409.a Nat.kthPrimorial
    rw [OMA.A189409H1.prim, OMA.A189409H1.N_eq]
  rw [h]
  exact OMA.A189409H1.N_prime
