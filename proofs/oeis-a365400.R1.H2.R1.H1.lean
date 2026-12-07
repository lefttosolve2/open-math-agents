import OMAReductions.R_oeis_a365400_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PrimeCounting

namespace A365400Lower

def fastPhi (n : ℕ) : ℕ :=
  if _hn : 1 < n then
    let p := n.minFac
    let q := n / p
    (if p ∣ q then p else p - 1) * fastPhi q
  else n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem fastPhi_eq (n : ℕ) : fastPhi n = n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fastPhi]
    split
    next hn =>
      dsimp only
      have hp := Nat.minFac_prime (n := n) (by omega)
      rw [ih _ (Nat.div_lt_self (by omega) hp.one_lt)]
      have heq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' n.minFac_dvd
      split
      next hd => rw [← Nat.totient_mul_of_prime_of_dvd hp hd, heq]
      next hd => rw [← Nat.totient_mul_of_prime_of_not_dvd hp hd, heq]
    next hn =>
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp

def down (i j : ℕ) : Prop := i < j ∧ fastPhi (j + 1) < fastPhi (i + 1)

def up (i j : ℕ) : Prop := i < j ∧ fastPhi (i + 1) ≤ fastPhi (j + 1)

instance : DecidableRel down := fun i j => by unfold down; infer_instance
instance : DecidableRel up := fun i j => by unfold up; infer_instance

instance : Trans down down down := ⟨fun hij hjk => ⟨hij.1.trans hjk.1, hjk.2.trans hij.2⟩⟩
instance : Trans up up up := ⟨fun hij hjk => ⟨hij.1.trans hjk.1, hij.2.trans hjk.2⟩⟩

/-- Decode base-65536 coordinates. The leading digit one records the number of entries. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => n % 65536 :: unpack k (n / 65536)

def decode (n : ℕ) : List ℕ := unpack (n.log2 / 16) n

def chainCheck {α : Type} (r : α → α → Prop) [DecidableRel r] : List α → Bool
  | a :: b :: xs => decide (r a b) && chainCheck r (b :: xs)
  | _ => true

theorem chainCheck_spec {α : Type} (r : α → α → Prop) [DecidableRel r] (l : List α) :
    chainCheck r l = true ↔ l.IsChain r := by
  induction l using List.twoStepInduction with
  | nil => simp [chainCheck]
  | singleton a => simp [chainCheck]
  | cons_cons a b l _ ih => simp [chainCheck, List.isChain_cons_cons, ih]

def downCheck (g : List (List ℕ)) : Bool :=
  g.all fun p => !p.isEmpty && chainCheck down p

theorem downCheck_spec {g : List (List ℕ)} (h : downCheck g = true) :
    ∀ p ∈ g, p ≠ [] ∧ p.Pairwise down := by
  intro p hp
  have hc := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
  exact ⟨hc.1, List.isChain_iff_pairwise.mp ((chainCheck_spec _ _).mp hc.2)⟩

def countPrime (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countPrime a n + if 2 ≤ a + n ∧ (a + n).minFac = a + n then 1 else 0

theorem countPrime_eq (a n : ℕ) : countPrime a n = Nat.count (fun k => (a + k).Prime) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countPrime, ih, Nat.count_succ, Nat.prime_def_minFac]

theorem count_step {a b sa sb : ℕ} (h₁ : Nat.count Nat.Prime a = sa)
    (h₂ : countPrime a b = sb) : Nat.count Nat.Prime (a+b) = sa+sb := by
  rw [Nat.count_add, h₁, ← countPrime_eq, h₂]


private def wheel : Nat := 788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem wheel_eq : wheel = Nat.factorial 200 := by decide +kernel

private def Witness (xs : List Nat) (len first : Nat) : Prop :=
  xs.length = len ∧ xs.head? = some first ∧ xs.IsChain up ∧ ∀ i ∈ xs, i < 31957

private theorem startWitness {xs : List Nat} {n a : Nat} (hlen : xs.length = n)
    (hhead : xs.head? = some a) (hc : chainCheck up xs = true)
    (hb : xs.all (fun i => decide (i < 31957)) = true) : Witness xs n a :=
  ⟨hlen, hhead, (chainCheck_spec _ _).mp hc,
    fun i hi => of_decide_eq_true (List.all_eq_true.mp hb i hi)⟩

private theorem appendWitness {xs ys : List Nat} {m n first left right : Nat}
    (hx : Witness xs m first) (hy : Witness ys n right)
    (hlast : xs.getLast? = some left) (hjoin : up left right) : Witness (xs ++ ys) (m+n) first := by
  obtain ⟨hxlen, hxhead, hxchain, hxbound⟩ := hx
  obtain ⟨hylen, hyhead, hychain, hybound⟩ := hy
  refine ⟨by simp [List.length_append, hxlen, hylen], by simp [hxhead], hxchain.append hychain ?_, ?_⟩
  · intro x hx y hy
    change xs.getLast? = some x at hx
    change ys.head? = some y at hy
    rw [hlast, Option.some.injEq] at hx
    rw [hyhead, Option.some.injEq] at hy
    subst x
    subst y
    exact hjoin
  · intro i hi
    exact (List.mem_append.mp hi).elim (hxbound i) (hybound i)

private theorem prime_iff_wheel {n : Nat} (hlo : 200 < n) (hhi : n ≤ 31957) :
    n.Prime ↔ n.Coprime wheel := by
  rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
  constructor
  · intro hp
    simpa [hp.minFac_eq] using hlo
  · intro hmin
    by_contra hp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hlarge : 201 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

private def countWheel (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => countWheel a k + if (a+k).Coprime wheel then 1 else 0

private theorem countWheel_eq (a b : Nat) (ha : 200 < a) (hb : a+b ≤ 31958) :
    countWheel a b = Nat.count (fun k => (a+k).Prime) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have he := prime_iff_wheel (n := a+b) (by omega) (by omega)
    simp only [countWheel, Nat.count_succ, ih (by omega), ← he]

private theorem wheel_step {a b sa sb : Nat} (ha : 200 < a) (hb : a+b ≤ 31958)
    (h₁ : Nat.count Nat.Prime a = sa) (h₂ : countWheel a b = sb) :
    Nat.count Nat.Prime (a+b) = sa+sb := by
  rw [Nat.count_add, h₁, ← countWheel_eq a b ha hb, h₂]

private def b0 : List Nat := decode 0x10253024f0248024702370231022b02290223021d02190217020d020b020101ff01fb01f501ef01ee01e701e101dd01d701d101c901c501c301bd01b301ab01a7019b0193018d018901830181017d017701690165016301590157014d014b0147013b0139012d012901270123011c011b01150111010b010500ff00fe00fd00f700f300eb00e700e100d900d500d300cd00c900c200c100bb00b700b100ab00a500a400a3009d009700930091008d0087007f007b007900750073006f00680067005d005b00570051004b00490043003f003d0039003700330031002f00270021001f001b001900170013000f000e000d000b0009000700050003000200010000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b0Len : b0.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b0Head : b0.head? = some 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b0Last : b0.getLast? = some 595 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b0Up : chainCheck up b0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b0Bound : b0.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b0Facts : Witness b0 128 0 :=
  startWitness b0Len b0Head b0Up b0Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b0Join : up 595 603 := by decide +kernel

private def b1 : List Nat := decode 0x105b905ad05a7059d059b0597058f058305790573056b056705550549054305410537052b0529052505190517050d0505050104fa04f304ef04e704e304db04d504d104cb04c904bd04b704b104ad04a704a104950493048f048104750471046b046504630459045704530447043b04390433042f041b04170411040303ff03f903f703ed03eb03e503df03cf03ce03c303bd03bb03af03a3039d039903930391038b03870381037b0375036d03670361035d0357034b034903450337033103270321031b0319031303090307030302fd02fb02f502ef02dd02d302cd02cb02c702c102b902b502b302af02a1029b0297028f0279027702730271026d0265025b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b1Len : b1.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b1Head : b1.head? = some 603 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b1Last : b1.getLast? = some 1465 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b1Up : chainCheck up b1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b1Bound : b1.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b1Facts : Witness b1 128 603 :=
  startWitness b1Len b1Head b1Up b1Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b1Join : up 1465 1467 := by decide +kernel

private def b2 : List Nat := decode 0x10981097b0979096f09630961095b0951094f09430939092b0927091f0903090108fd08eb08e308d708d108cb08c708b908b308af08a7089d0891088b08890885087d0877087308670859084d084908370831082f0823081d0811080d080707ff07f907f507f307ef07e107db07d707cb07c907bd07ad07ab07a1079b0795078d0787077b07770771076507590751074b07470741073b0733072d07270723071d0717070f070306f706ed06eb06e506e106db06da06cf06c306bd06bb06b506b106af06970693068d068b06790675066d0669066306550651064f064306390637063306270613060f0607060105fb05f705f105eb05e905dd05d305cd05c505bb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b2Len : b2.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b2Head : b2.head? = some 1467 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b2Last : b2.getLast? = some 2433 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b2Up : chainCheck up b2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b2Bound : b2.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b2Facts : Witness b2 128 1467 :=
  startWitness b2Len b2Head b2Up b2Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b2Join : up 2433 2445 := by decide +kernel

private def b3 : List Nat := decode 0x10d630d590d530d450d410d390d2f0d270d1b0d170d090d050cfd0cf30cf10ceb0cdb0cd30cc90cc70cb50cab0ca90ca50ca30c990c910c8d0c870c810c790c730c6f0c670c5d0c550c4b0c450c3d0c2d0c270c210c190c130c0f0c030bf70bef0be30bd70bd30bcd0bbb0bb50ba90ba70ba10b9d0b9b0b950b910b8b0b7d0b770b730b650b5b0b590b550b4f0b3d0b3b0b370b310b290b250b1d0b130b070b010af30aed0ae70ad70acb0ac90ab90aad0aab0aa10a930a870a830a6f0a5d0a570a530a510a4d0a4b0a350a330a2d0a290a210a1b0a150a110a0b0a050a0309fd09f909e709e609df09cf09c709c109b709ab09a909a3099d099909970993098d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b3Len : b3.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b3Head : b3.head? = some 2445 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b3Last : b3.getLast? = some 3427 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b3Up : chainCheck up b3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b3Bound : b3.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b3Facts : Witness b3 128 2445 :=
  startWitness b3Len b3Head b3Up b3Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b3Join : up 3427 3435 := by decide +kernel

private def b4 : List Nat := decode 0x11197118b1185117d11791173116711591153114f113d113b1135112311171113110b110510fb10ef10e710e110d110cf10bd10b910b310b110a510a1109b10931081107d106b1065106310571051104d10471041103b10291023101d101b100f0fff0ff30fed0feb0fe70fd90fd50fd30fc30fc10fb70faf0f9d0f990f970f930f910f850f7b0f750f690f5b0f570f430f3d0f390f370f2b0f1b0f190f150f0f0ef70ef10eef0ee30ed90ecb0ec10eb30ead0ea90ea30ea10e9d0e970e8f0e830e770e6d0e670e5b0e4f0e470e3d0e3b0e2b0e250e1f0e070df90df50def0de10ddb0dd70dcb0dc30dbd0db70db30db10da50d990d890d870d7b0d770d710d6b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b4Len : b4.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b4Head : b4.head? = some 3435 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b4Last : b4.getLast? = some 4503 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b4Up : chainCheck up b4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b4Bound : b4.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b4Facts : Witness b4 128 3435 :=
  startWitness b4Len b4Head b4Up b4Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b4Join : up 4503 4515 := by decide +kernel

private def b5 : List Nat := decode 0x115d915cd15c915b115af159d159715931581157915731569155b155715511543153d1531152d15271515150f1507150114fd14f514e914dd14cd14c514c114c014af14a714a3149b1497149114791471146b14671461145b1453144314421441143d1437142b142514231417140b140713fb13f913f313ed13e913dd13d513cf13b713b113ab139f138f1383136f13591357135313511347133b13351333132f1327131d131b13111309130312f712f312ed12e112df12c712c312bd12b712b112a912a3129d12991291128b128712731269125d1257124b124912451239122b120d12091207120311fb11f111e911dd11d711d111c711c111b911b511af11a3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b5Len : b5.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b5Head : b5.head? = some 4515 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b5Last : b5.getLast? = some 5593 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b5Up : chainCheck up b5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b5Bound : b5.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b5Facts : Witness b5 128 4515 :=
  startWitness b5Len b5Head b5Up b5Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b5Join : up 5593 5595 := by decide +kernel

private def b6 : List Nat := decode 0x11a2f1a1d1a131a0b1a051a0119fb19f519ed19e719e319e119d719c919c519b719a71993198f19751971196b1969196519571953194b194719391933192919231921191b1911190f190318f318ed18e718df18cf18c118bd18bb18b518ab1897188b1881187b1861185d185b184f1843183318271821181b1815180d180717f517eb17e917d117cb17c717c117b917af17a7179d179b1795178517771771176d176b1753174f1743173b17371731172b1725172317191717171116fb16f516ef16e716dd16cb16c916b916b716b316ad16ab16a1169b168d167d167b1677166f1663165916531651164b1645163b1635162916271621160f160315e715e115db

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b6Len : b6.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b6Head : b6.head? = some 5595 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b6Last : b6.getLast? = some 6703 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b6Up : chainCheck up b6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b6Bound : b6.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b6Facts : Witness b6 128 5595 :=
  startWitness b6Len b6Head b6Up b6Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b6Join : up 6703 6711 := by decide +kernel

private def b7 : List Nat := decode 0x11e9d1e991e8d1e871e7b1e731e6f1e611e571e511e491e371e331e2d1e2b1e191e151e0d1df11def1de31ddd1dd91dcb1dc71db51db31da91da11d971d851d831d711d6d1d671d611d5b1d531d471d431d3b1d351d2b1d291d1d1d131d0d1d071cf91cef1ce11cdb1cd51ccf1cb91cb71cb11cad1c9b1c951c8f1c7b1c771c691c5d1c571c4d1c4b1c411c391c2d1c231c111c0f1bfd1bf91bf31beb1be51bdb1bcd1bc91bc31bb71ba91ba51b991b971b911b8d1b871b7b1b791b6f1b671b631b551b4b1b451b331b191b151b131b0d1b091b011af71af11aef1ae31ad71ad11ac71ab31aa91aa71a9d1a8b1a831a7d1a791a731a591a551a4f1a411a3d1a37

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b7Len : b7.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b7Head : b7.head? = some 6711 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b7Last : b7.getLast? = some 7837 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b7Up : chainCheck up b7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b7Bound : b7.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b7Facts : Witness b7 128 6711 :=
  startWitness b7Len b7Head b7Up b7Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b7Join : up 7837 7855 := by decide +kernel

private def b8 : List Nat := decode 0x1232f23192317230b2305230122fb22f322e722dd22d122cf22bd22b322b122a72293228d2289227b22772271226b2259224d2247222f22272217220b220921f921f721e521e121df21cf21c321a3219f2181217b21752173216721632161215d214b2149214521432139213721272121210d2109210320fb20f520f120e520d720d120cb20c720af20a320a1209b208f2083207d20792077207120552053204920472041203d203b2037201d201320051fff1ff91ff51fe71fdd1fdb1fd71fd11fcf1fb31fb11fab1fa71fa11f871f831f751f6b1f691f651f591f4d1f4b1f451f411f3b1f331f2f1f271f231f0b1efd1ef71eeb1ed51ed31ecd1eb71eb11eaf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b8Len : b8.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b8Head : b8.head? = some 7855 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b8Last : b8.getLast? = some 9007 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b8Up : chainCheck up b8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b8Bound : b8.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b8Facts : Witness b8 128 7855 :=
  startWitness b8Len b8Head b8Up b8Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b8Join : up 9007 9013 := by decide +kernel

private def b9 : List Nat := decode 0x127d927d527d327bd27bb27b127ab27a9278b27852775276f2763275d2757273d273927252721271b2715270d2707270126f526d926d126cd26b926b326af26a726a3269d2691268b268926852677266d266b2667265f264f263b26372631262326192613260d260725f925ef25e725db25c325bd25ab25a12599258f25872581257d257b2571256925652563255d25532547253b2533252d2523251d2517250f24f924f124e724e124d324bd24bb24ab24a524972493248d248b24812473246d2461245724512445243d2439241b24192413240f240723f723e923e323dd23d323cd23bb23af23a323a12389238523832373236b2355234d2349234723412335

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b9Len : b9.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b9Head : b9.head? = some 9013 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b9Last : b9.getLast? = some 10201 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b9Up : chainCheck up b9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b9Bound : b9.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b9Facts : Witness b9 128 9013 :=
  startWitness b9Len b9Head b9Up b9Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b9Join : up 10201 10203 := by decide +kernel

private def b10 : List Nat := decode 0x12c712c6b2c652c532c4f2c432c352c312c292c252c1d2c112c0d2c0b2c072bed2bcf2bc32bb72bb32bad2b9b2b992b932b892b812b752b692b632b5f2b3b2b352b2f2b272b212b1d2b052b032afd2af92af32ae72ad52ad32acd2ac92abd2ab72aaf2aa32a912a872a812a7b2a792a6d2a632a5b2a552a512a4b2a492a3d2a2d2a2b2a212a152a132a0f2a0329fb29eb29d329cd29c529bb29a9299b2995298b298329792977296d2961295f294f29472941293d29372931292f2923291928f328e928e328e128dd28d728cf28c328b728b128a72899288928872883287b2875286f285d2857284b284728412835282f2817280f27fd27f727f327f127e727db

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b10Len : b10.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b10Head : b10.head? = some 10203 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b10Last : b10.getLast? = some 11377 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b10Up : chainCheck up b10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b10Bound : b10.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b10Facts : Witness b10 128 10203 :=
  startWitness b10Len b10Head b10Up b10Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b10Join : up 11377 11383 := by decide +kernel

private def b11 : List Nat := decode 0x1311d31173109310330fd30f930f730ed30e130cd30c330bb30b730a930993093309130873075306d30693067304f304330393037302b3025301b300f2ffd2feb2fe92fe52fd72fd32fd12fc12fa92fa32f972f912f8f2f832f7d2f732f712f652f5f2f4f2f3d2f3b2f372f2b2f292f192f0b2ef52eef2ee32edb2ed72ec52eb92ea72e9f2e872e812e772e6b2e652e632e572e4d2e4b2e472e332e2f2e232e1d2e112df72df12ded2deb2dd92dd52dcf2dc12dbb2db52db12da52d9d2d972d932d852d792d732d6f2d672d5d2d5b2d572d512d432d3d2d372d2d2d252d1b2cfb2cf72cef2cdd2cd92cd12cc72cb32ca92ca72ca32c9d2c972c8b2c892c792c77

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b11Len : b11.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b11Head : b11.head? = some 11383 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b11Last : b11.getLast? = some 12573 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b11Up : chainCheck up b11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b11Bound : b11.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b11Facts : Witness b11 128 11383 :=
  startWitness b11Len b11Head b11Up b11Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b11Join : up 12573 12591 := by decide +kernel

private def b12 : List Nat := decode 0x135fd35f535ef35e335df35c735ad35a935a3359d3591358f357135673561355935553553354f353b352535173511350d350734fb34f934f534f334e734d534d134b334ab34a1349f3483347d347b346f345d3459344b34453441343b342d342734213417340b34093405340333f933f733eb33db33d933cf33c733c333b533af339d3393338d338b336f336133553351334f3331332d3327331f330132f132eb32e332d732d332cb32b532af32a732a132973291328f327332673261325332473243323732293223321f320731f931e931e731db31d531cb31c931bd31b331b131ad31a1319f31833181317b31773171316b316531593157314d31393135312f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b12Len : b12.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b12Head : b12.head? = some 12591 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b12Last : b12.getLast? = some 13821 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b12Up : chainCheck up b12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b12Bound : b12.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b12Facts : Witness b12 128 12591 :=
  startWitness b12Len b12Head b12Up b12Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b12Join : up 13821 13827 := by decide +kernel

private def b13 : List Nat := decode 0x13adb3ad13acf3ac33ab93ab73aa73a953a8f3a873a813a7d3a773a713a6b3a693a573a533a453a413a3b3a353a273a1b3a113a0f39f339f139e539df39c339c139b739ab399f3973396d39693963395b3949394539373931392b39193915390138f738eb38e538d338bb38af389d389b389738893883387938733865385b38593855384d3847383138253823381f37fb37f337ed37e737dd37d737cb37b737b137ad37a1379b379337893787377d376f3753374d374b37393733372f37233721371b370f36fd36f736f336e536db36d536cf36c736b136ab36a9369d3697368d368b36813675366d36673661365d364936453633362b3627361b361336093603

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b13Len : b13.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b13Head : b13.head? = some 13827 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b13Last : b13.getLast? = some 15067 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b13Up : chainCheck up b13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b13Bound : b13.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b13Facts : Witness b13 128 13827 :=
  startWitness b13Len b13Head b13Up b13Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b13Join : up 15067 15073 := by decide +kernel

private def b14 : List Nat := decode 0x13faf3fa33f9f3f753f693f673f633f5d3f573f563f4f3f433f393f313f2d3f213f0f3f073ef53eeb3ee93ed73ed33ecd3ecb3eb33ea13e9b3e973e913e8b3e833e773e713e673e5f3e4f3e473e353e1d3e193e173e013dfb3df93def3ddd3dd73dc53db93dab3da73d9b3d953d8d3d893d813d753d6f3d633d593d4b3d413d3b3d333d293d1d3d1b3d113d0f3cf73ce73ce13cdf3cc83cc33caf3ca33c9d3c993c933c913c793c6f3c673c5d3c5b3c573c493c333c2d3c2b3c253c1b3c153c0d3c013bf13be93be33bdf3bc73bc13bbb3bb53bb33bad3b973b8f3b6d3b6b3b673b533b4d3b493b433b3d3b313b2f3b113b0d3b0b3b073af93af53ae93ae33ae1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b14Len : b14.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b14Head : b14.head? = some 15073 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b14Last : b14.getLast? = some 16303 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b14Up : chainCheck up b14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b14Bound : b14.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b14Facts : Witness b14 128 15073 :=
  startWitness b14Len b14Head b14Up b14Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b14Join : up 16303 16311 := by decide +kernel

private def b15 : List Nat := decode 0x14495448f4471446144554453444f44414435442f441d441744134411440543f543f343ef43e143d143cb43c943c343b943ad439b438d4387438143694365435d43474341432d432943234309430342f942f742eb42e742cf42c742c342bd42bb42b542b1429d429742934291428b428742814273426f424f42434225421b42194213420741fd41f741eb41e341dd41d941cd41cb41c541af41a341974189418541714161415f414741434141413741174111410740fb40f940f340ef40e340d140c940c540bd40ab40a740a140994093408f4083407b4077406f40594051404d403b4039403540274021400b3fff3ffd3ff33feb3fe53fd53fcf3fc13fbb3fb7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b15Len : b15.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b15Head : b15.head? = some 16311 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b15Last : b15.getLast? = some 17557 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b15Up : chainCheck up b15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b15Bound : b15.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b15Facts : Witness b15 128 16311 :=
  startWitness b15Len b15Head b15Up b15Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b15Join : up 17557 17563 := by decide +kernel

private def b16 : List Nat := decode 0x149954989497b49774969495d4957494b49414935492f4927491b49174909490348fd48f948f148e748db48d548cd48c348bd48af48a34899488b48854881487b487948734851483748334831482d4827481f480f47f147eb47e547dd47d347c747bb47b947a947a7479b47914789477d47774761475b4759474d474747434729471d4713470b470746e746d746c546b146ab46a546a1469b4693468f4683466b46694665465d46574651464d4633462f46174611460b4605460345f745ed45e745d945cf45c145bb45b545a3459f457b4579456d45674563454f453d453945274521451b4513450d450944fd44f744e944e544e344d744cd44c544b3449d449b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b16Len : b16.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b16Head : b16.head? = some 17563 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b16Last : b16.getLast? = some 18837 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b16Up : chainCheck up b16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b16Bound : b16.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b16Facts : Witness b16 128 17563 :=
  startWitness b16Len b16Head b16Up b16Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b16Join : up 18837 18841 := by decide +kernel

private def b17 : List Nat := decode 0x14e734e6d4e694e4b4e434e374e314e2d4e2b4e1b4e0f4e034deb4de94ddd4db94db34da94da34d9b4d954d914d854d734d674d5b4d594d4f4d474d3d4d3b4d354d234d1d4d174d134d0b4d054d014cf54cef4cdd4cdb4cd74cd14ccf4cb34cb14ca54c9b4c954c7d4c774c6f4c634c514c4d4c474c334c294c274c1d4c1b4c154c0f4bf34bf14bed4bdf4bcf4bc14bb74bb14b9d4b994b874b7b4b794b614b574b434b3d4b394b334b2d4b254b1f4b0f4b034b014afb4af74ae54ae34ad34acb4ac74abb4aa74a9d4a954a8f4a794a774a674a614a5b4a4d4a474a3b4a314a2f4a174a0d4a0149f549f349ed49e949e349cf49c349bd49b949b149ad49a74999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b17Len : b17.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b17Head : b17.head? = some 18841 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b17Last : b17.getLast? = some 20083 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b17Up : chainCheck up b17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b17Bound : b17.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b17Facts : Witness b17 128 18841 :=
  startWitness b17Len b17Head b17Up b17Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b17Join : up 20083 20091 := by decide +kernel

private def b18 : List Nat := decode 0x153555353534d53415337532b531d5317530d530752f352ef52dd52db52d152c952c352b952b7529f528f5283527d527b526f5263525f52475241523352215209520551ed51e751d951d351c751c351bd51bb51b551b151ab51a9519f5187518151795175516f5163514f513d5133512d5113510f5107510150f750eb50e950cd50cb50c150bb50b950b550af50a150975091508f5083507d5079506b5061505f5041503d5035502f5019500d50054ffb4fef4fe74fe34fdd4fcb4fc54fb74fb34fab4fa74fa14f894f814f7b4f774f714f654f634f5d4f574f534f4d4f394f354f294f174f0b4efd4eed4eeb4ee54ed94ed54ec74ebd4ebb4ea94ea54e994e7b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b18Len : b18.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b18Head : b18.head? = some 20091 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b18Last : b18.getLast? = some 21333 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b18Up : chainCheck up b18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b18Bound : b18.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b18Facts : Witness b18 128 20091 :=
  startWitness b18Len b18Head b18Up b18Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b18Join : up 21333 21367 := by decide +kernel

private def b19 : List Nat := decode 0x15853584b5845583b582d5823581d581b58175811580f57f957f157e557db57d557cd5799579757875779576f5767575b575157495745573757335731572d572757195713570356f556eb56dd56d956d356d156c756a9569d5695567d56795677566b56655661565f564f5643563b5625560b560755fb55f555f355e755e155d555cf55b955ab55a7559b559955935589557b55755571556f555f55475539552d552355155511550b5505550354f754f354e554db54d954d554c954c754bd54b754ab54a954a3549d54975493547b545d545b5457544954435439542b5427541f5407540153f753e553d953d753d153c553ad53a953a7539b538b5385537d5377

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b19Len : b19.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b19Head : b19.head? = some 21367 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b19Last : b19.getLast? = some 22611 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b19Up : chainCheck up b19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b19Bound : b19.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b19Facts : Witness b19 128 21367 :=
  startWitness b19Len b19Head b19Up b19Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b19Join : up 22611 22621 := by decide +kernel

private def b20 : List Nat := decode 0x15d615d495d455d395d2d5d255d0f5d035cfd5cf15cef5cdd5cd75ccb5cc75cb55caf5c9b5c975c8f5c7d5c715c6d5c675c665c5f5c475c3d5c3b5c315c235c195c0d5c055c015bef5be35bdb5bd75bbd5bb35bab5ba55b935b8d5b895b835b775b6b5b695b655b635b515b4b5b415b3b5b395b2f5b275b115b0b5af35ae75ae15adf5acf5ac15abb5ab75aaf5aa35a995a915a875a7b5a755a6f5a5b5a4b5a3d5a395a375a0d59fd59f759ef59dd59d359d159c559c159bb59b559b359a3599d5995598f596d596759595953594f5947593d593b592f59175913590d590158f358ef58e358d758d158cb58b158ad58a7589f588758815871586b58695863585d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b20Len : b20.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b20Head : b20.head? = some 22621 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b20Last : b20.getLast? = some 23905 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b20Up : chainCheck up b20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b20Bound : b20.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b20Facts : Witness b20 128 22621 :=
  startWitness b20Len b20Head b20Up b20Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b20Join : up 23905 23917 := by decide +kernel

private def b21 : List Nat := decode 0x16259624d6241623b6231622f62136211620761fb61f961f561f361ef61dd61db61c961c361bd61ad61a1619b6195618d6187617d61776171616f61536151614561336129612761236121610b610960f960f160eb60e160db60d360cf60b560b160a9609f608760756073606f60576051604b60456037601b601960015ffb5ff15fe95fd95fd75fd35fcd5fcb5fb95fb55faf5fa75fa35fa15f9d5f855f835f655f555f535f495f475f2f5f235f1f5f075f015efb5ef95ee95ee75ee35edd5ecb5ead5ea15e995e955e935e895e815e7b5e775e6f5e575e535e515e4d5e335e215e175e115e095deb5ddb5dd55dcd5dc75db75daf5d995d8b5d855d815d735d6d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b21Len : b21.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b21Head : b21.head? = some 23917 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b21Last : b21.getLast? = some 25177 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b21Up : chainCheck up b21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b21Bound : b21.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b21Facts : Witness b21 128 23917 :=
  startWitness b21Len b21Head b21Up b21Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b21Join : up 25177 25195 := by decide +kernel

private def b22 : List Nat := decode 0x1675767456741673b6727671b6717670566fd66f166e566d566d366cd66c366bd66b566ab66a3668d668b668166696663665d665b6655664b66496637660d660365f165e565e365d965d765d165c765af65a765a1659d65976591656d656b6565655f654f6543653d6531652f65236519651364f564ed64e964e764dd64d564cb64c564c364b964b164a7648f6487646b64696453645164476439642d642964176411640f63fd63f363ed63d963d363cf63b763ab63a963976393638d6385637b636763636361635b63516343633d63316321631b63146307630362fd62f762ef62e362d962d762cd62cb62c162b962b362af629b62956289628562736271626b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b22Len : b22.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b22Head : b22.head? = some 25195 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b22Last : b22.getLast? = some 26455 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b22Up : chainCheck up b22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b22Bound : b22.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b22Facts : Witness b22 128 25195 :=
  startWitness b22Len b22Head b22Up b22Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b22Join : up 26455 26457 := by decide +kernel

private def b23 : List Nat := decode 0x16c676c616c576c4f6c376c276c216c136c0d6c096c076bfc6bfb6beb6bdd6bcd6bcb6bc76bb96baf6b8b6b856b7d6b796b6d6b5b6b536b476b416b3b6b356b316b236b1d6b196b016af96af56aed6ae36ae16add6acf6ac36ab36aab6aa76aa16a9f6a816a776a656a596a4b6a396a2f6a236a1b6a116a0f69fd69f769f369eb69e769e169cf69c169ab69a569a3699169756967695d69576949694369396933692d692169156907690168fb68f768d968d368d168c568bb68b368ad68a96897688b688968836877686d685b684f684368356831682f681d68176813680b6807680167f967f367ef67e167d767b767b367a5679f678f678767816771676b6759

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b23Len : b23.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b23Head : b23.head? = some 26457 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b23Last : b23.getLast? = some 27751 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b23Up : chainCheck up b23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b23Bound : b23.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b23Facts : Witness b23 128 26457 :=
  startWitness b23Len b23Head b23Up b23Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b23Join : up 27751 27753 := by decide +kernel

private def b24 : List Nat := decode 0x1719171897177716d7153714d713b71377131712f711d7113710770f970f370e770e170dd70cb70c970bd70b770b370ad70ab70a5709b7095708f70817070706970657063704b704770417023701570096ff76fed6fe76fe16fdb6fcf6fbd6fbb6faf6f976f916f6f6f636f5b6f556f516f456f436f376f276f196f136f0f6efd6efb6ee96edf6ec16eb96ea76e9d6e9b6e976e916e896e7d6e736e676e5f6e476e436e376e0d6e0b6e056e016dfb6def6de76dd16dcb6dc56db76dab6da16d996d936d8f6d756d716d636d5d6d596d576d536d3b6d2f6d1d6d1b6d176d036ceb6cdb6cd96cd56ccf6cc36cc16cbb6cb16ca56c9d6c996c936c8b6c756c6d6c69

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b24Len : b24.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b24Head : b24.head? = some 27753 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b24Last : b24.getLast? = some 29073 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b24Up : chainCheck up b24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b24Bound : b24.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b24Facts : Witness b24 128 27753 :=
  startWitness b24Len b24Head b24Up b24Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b24Join : up 29073 29085 := by decide +kernel

private def b25 : List Nat := decode 0x176897687767b767176637659765376457641763576237621761b7617760f75f975f375eb75e575d575d375c975c775c375c175b775a975a37599758b75877573756f7551754b7549752b751f750f750374fb74f174ef74e374d974d774d374cd74c574b574af74a774a17495748b74837477746b74617455744f743d7437742974257423741f73f573e773e373dd73d573cb73c973b973a7739973877383737d7375736f735d7357734d734173357329732373217315730572f972f172e772db72d572d372c772b772997293728b72817279726f7263725d725772517249724572397233722b7203720171fd71ef71d771cb71c571c171b971ad71a971a7719d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b25Len : b25.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b25Head : b25.head? = some 29085 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b25Last : b25.getLast? = some 30345 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b25Up : chainCheck up b25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b25Bound : b25.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b25Facts : Witness b25 128 29085 :=
  startWitness b25Len b25Head b25Up b25Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b25Join : up 30345 30355 := by decide +kernel

private def b26 : List Nat := decode 0x17b917b8b7b817b757b737b697b5d7b577b4f7b397b377b2d7b2b7b217b1b7b137b097b037af57af17aeb7ae97ae57add7ad77ac77ab37a977a857a837a7d7a777a6d7a677a597a537a417a3d7a3b7a377a317a237a197a177a0579ef79e179cf79c379bd79b979b379a1798d7987797d7969795f7947793b7933792d792779237911790978f378e178df78cf78bb78b778ab78a5789d7893788578697867785b78577851784b783d7837782d782b7821781b78197803780177fd77e977e377d377c777c177ad77a17795778f778377777771776d776b7767775b7759774d7749773d7735772f77137711770176f576e176db76d776cf76bd76b176a7769b7693

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b26Len : b26.length = 128 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b26Head : b26.head? = some 30355 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b26Last : b26.getLast? = some 31633 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b26Up : chainCheck up b26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b26Bound : b26.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b26Facts : Witness b26 128 30355 :=
  startWitness b26Len b26Head b26Up b26Bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b26Join : up 31633 31645 := by decide +kernel

private def b27 : List Nat := decode 0x17cd47cce7ccc7cc67cc27cbc7cb67cb47cb27cac7ca67ca07c9f7c8f7c817c6b7c657c5d7c517c457c3b7c397c337c2f7c217c1d7c117c097c037bf77bf37be57bdf7bbb7baf7b9d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b27Len : b27.length = 36 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b27Head : b27.head? = some 31645 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b27Last : b27.getLast? = some 31956 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b27Up : chainCheck up b27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem b27Bound : b27.all (fun i => decide (i < 31957)) = true := by decide +kernel

private theorem b27Facts : Witness b27 36 31645 :=
  startWitness b27Len b27Head b27Up b27Bound

private def suffix27 := b27
private theorem suffix27Facts : Witness suffix27 36 31645 :=
  b27Facts

private def suffix26 := b26 ++ suffix27
private theorem suffix26Facts : Witness suffix26 164 30355 :=
  appendWitness b26Facts suffix27Facts b26Last b26Join

private def suffix25 := b25 ++ suffix26
private theorem suffix25Facts : Witness suffix25 292 29085 :=
  appendWitness b25Facts suffix26Facts b25Last b25Join

private def suffix24 := b24 ++ suffix25
private theorem suffix24Facts : Witness suffix24 420 27753 :=
  appendWitness b24Facts suffix25Facts b24Last b24Join

private def suffix23 := b23 ++ suffix24
private theorem suffix23Facts : Witness suffix23 548 26457 :=
  appendWitness b23Facts suffix24Facts b23Last b23Join

private def suffix22 := b22 ++ suffix23
private theorem suffix22Facts : Witness suffix22 676 25195 :=
  appendWitness b22Facts suffix23Facts b22Last b22Join

private def suffix21 := b21 ++ suffix22
private theorem suffix21Facts : Witness suffix21 804 23917 :=
  appendWitness b21Facts suffix22Facts b21Last b21Join

private def suffix20 := b20 ++ suffix21
private theorem suffix20Facts : Witness suffix20 932 22621 :=
  appendWitness b20Facts suffix21Facts b20Last b20Join

private def suffix19 := b19 ++ suffix20
private theorem suffix19Facts : Witness suffix19 1060 21367 :=
  appendWitness b19Facts suffix20Facts b19Last b19Join

private def suffix18 := b18 ++ suffix19
private theorem suffix18Facts : Witness suffix18 1188 20091 :=
  appendWitness b18Facts suffix19Facts b18Last b18Join

private def suffix17 := b17 ++ suffix18
private theorem suffix17Facts : Witness suffix17 1316 18841 :=
  appendWitness b17Facts suffix18Facts b17Last b17Join

private def suffix16 := b16 ++ suffix17
private theorem suffix16Facts : Witness suffix16 1444 17563 :=
  appendWitness b16Facts suffix17Facts b16Last b16Join

private def suffix15 := b15 ++ suffix16
private theorem suffix15Facts : Witness suffix15 1572 16311 :=
  appendWitness b15Facts suffix16Facts b15Last b15Join

private def suffix14 := b14 ++ suffix15
private theorem suffix14Facts : Witness suffix14 1700 15073 :=
  appendWitness b14Facts suffix15Facts b14Last b14Join

private def suffix13 := b13 ++ suffix14
private theorem suffix13Facts : Witness suffix13 1828 13827 :=
  appendWitness b13Facts suffix14Facts b13Last b13Join

private def suffix12 := b12 ++ suffix13
private theorem suffix12Facts : Witness suffix12 1956 12591 :=
  appendWitness b12Facts suffix13Facts b12Last b12Join

private def suffix11 := b11 ++ suffix12
private theorem suffix11Facts : Witness suffix11 2084 11383 :=
  appendWitness b11Facts suffix12Facts b11Last b11Join

private def suffix10 := b10 ++ suffix11
private theorem suffix10Facts : Witness suffix10 2212 10203 :=
  appendWitness b10Facts suffix11Facts b10Last b10Join

private def suffix9 := b9 ++ suffix10
private theorem suffix9Facts : Witness suffix9 2340 9013 :=
  appendWitness b9Facts suffix10Facts b9Last b9Join

private def suffix8 := b8 ++ suffix9
private theorem suffix8Facts : Witness suffix8 2468 7855 :=
  appendWitness b8Facts suffix9Facts b8Last b8Join

private def suffix7 := b7 ++ suffix8
private theorem suffix7Facts : Witness suffix7 2596 6711 :=
  appendWitness b7Facts suffix8Facts b7Last b7Join

private def suffix6 := b6 ++ suffix7
private theorem suffix6Facts : Witness suffix6 2724 5595 :=
  appendWitness b6Facts suffix7Facts b6Last b6Join

private def suffix5 := b5 ++ suffix6
private theorem suffix5Facts : Witness suffix5 2852 4515 :=
  appendWitness b5Facts suffix6Facts b5Last b5Join

private def suffix4 := b4 ++ suffix5
private theorem suffix4Facts : Witness suffix4 2980 3435 :=
  appendWitness b4Facts suffix5Facts b4Last b4Join

private def suffix3 := b3 ++ suffix4
private theorem suffix3Facts : Witness suffix3 3108 2445 :=
  appendWitness b3Facts suffix4Facts b3Last b3Join

private def suffix2 := b2 ++ suffix3
private theorem suffix2Facts : Witness suffix2 3236 1467 :=
  appendWitness b2Facts suffix3Facts b2Last b2Join

private def suffix1 := b1 ++ suffix2
private theorem suffix1Facts : Witness suffix1 3364 603 :=
  appendWitness b1Facts suffix2Facts b1Last b1Join

private def suffix0 := b0 ++ suffix1
private theorem suffix0Facts : Witness suffix0 3492 0 :=
  appendWitness b0Facts suffix1Facts b0Last b0Join

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock0 : countPrime 0 201 = 46 := by decide +kernel

private theorem pc0 : Nat.count Nat.Prime 201 = 46 := by
  have hc : countPrime 0 201 = Nat.count Nat.Prime 201 := by
    simpa only [Nat.zero_add] using countPrime_eq 0 201
  exact hc.symm.trans pcBlock0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock1 : countWheel 201 512 = 81 := by decide +kernel

private theorem pc1 : Nat.count Nat.Prime 713 = 127 :=
  wheel_step (a := 201) (b := 512) (sa := 46)
    (sb := 81) (by decide) (by decide) pc0 pcBlock1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock2 : countWheel 713 512 = 73 := by decide +kernel

private theorem pc2 : Nat.count Nat.Prime 1225 = 200 :=
  wheel_step (a := 713) (b := 512) (sa := 127)
    (sb := 73) (by decide) (by decide) pc1 pcBlock2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock3 : countWheel 1225 512 = 70 := by decide +kernel

private theorem pc3 : Nat.count Nat.Prime 1737 = 270 :=
  wheel_step (a := 1225) (b := 512) (sa := 200)
    (sb := 70) (by decide) (by decide) pc2 pcBlock3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock4 : countWheel 1737 512 = 64 := by decide +kernel

private theorem pc4 : Nat.count Nat.Prime 2249 = 334 :=
  wheel_step (a := 1737) (b := 512) (sa := 270)
    (sb := 64) (by decide) (by decide) pc3 pcBlock4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock5 : countWheel 2249 512 = 68 := by decide +kernel

private theorem pc5 : Nat.count Nat.Prime 2761 = 402 :=
  wheel_step (a := 2249) (b := 512) (sa := 334)
    (sb := 68) (by decide) (by decide) pc4 pcBlock5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock6 : countWheel 2761 512 = 60 := by decide +kernel

private theorem pc6 : Nat.count Nat.Prime 3273 = 462 :=
  wheel_step (a := 2761) (b := 512) (sa := 402)
    (sb := 60) (by decide) (by decide) pc5 pcBlock6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock7 : countWheel 3273 512 = 64 := by decide +kernel

private theorem pc7 : Nat.count Nat.Prime 3785 = 526 :=
  wheel_step (a := 3273) (b := 512) (sa := 462)
    (sb := 64) (by decide) (by decide) pc6 pcBlock7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock8 : countWheel 3785 512 = 63 := by decide +kernel

private theorem pc8 : Nat.count Nat.Prime 4297 = 589 :=
  wheel_step (a := 3785) (b := 512) (sa := 526)
    (sb := 63) (by decide) (by decide) pc7 pcBlock8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock9 : countWheel 4297 512 = 58 := by decide +kernel

private theorem pc9 : Nat.count Nat.Prime 4809 = 647 :=
  wheel_step (a := 4297) (b := 512) (sa := 589)
    (sb := 58) (by decide) (by decide) pc8 pcBlock9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock10 : countWheel 4809 512 = 57 := by decide +kernel

private theorem pc10 : Nat.count Nat.Prime 5321 = 704 :=
  wheel_step (a := 4809) (b := 512) (sa := 647)
    (sb := 57) (by decide) (by decide) pc9 pcBlock10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock11 : countWheel 5321 512 = 61 := by decide +kernel

private theorem pc11 : Nat.count Nat.Prime 5833 = 765 :=
  wheel_step (a := 5321) (b := 512) (sa := 704)
    (sb := 61) (by decide) (by decide) pc10 pcBlock11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock12 : countWheel 5833 512 = 61 := by decide +kernel

private theorem pc12 : Nat.count Nat.Prime 6345 = 826 :=
  wheel_step (a := 5833) (b := 512) (sa := 765)
    (sb := 61) (by decide) (by decide) pc11 pcBlock12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock13 : countWheel 6345 512 = 55 := by decide +kernel

private theorem pc13 : Nat.count Nat.Prime 6857 = 881 :=
  wheel_step (a := 6345) (b := 512) (sa := 826)
    (sb := 55) (by decide) (by decide) pc12 pcBlock13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock14 : countWheel 6857 512 = 56 := by decide +kernel

private theorem pc14 : Nat.count Nat.Prime 7369 = 937 :=
  wheel_step (a := 6857) (b := 512) (sa := 881)
    (sb := 56) (by decide) (by decide) pc13 pcBlock14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock15 : countWheel 7369 512 = 59 := by decide +kernel

private theorem pc15 : Nat.count Nat.Prime 7881 = 996 :=
  wheel_step (a := 7369) (b := 512) (sa := 937)
    (sb := 59) (by decide) (by decide) pc14 pcBlock15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock16 : countWheel 7881 512 = 55 := by decide +kernel

private theorem pc16 : Nat.count Nat.Prime 8393 = 1051 :=
  wheel_step (a := 7881) (b := 512) (sa := 996)
    (sb := 55) (by decide) (by decide) pc15 pcBlock16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock17 : countWheel 8393 512 = 57 := by decide +kernel

private theorem pc17 : Nat.count Nat.Prime 8905 = 1108 :=
  wheel_step (a := 8393) (b := 512) (sa := 1051)
    (sb := 57) (by decide) (by decide) pc16 pcBlock17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock18 : countWheel 8905 512 = 56 := by decide +kernel

private theorem pc18 : Nat.count Nat.Prime 9417 = 1164 :=
  wheel_step (a := 8905) (b := 512) (sa := 1108)
    (sb := 56) (by decide) (by decide) pc17 pcBlock18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock19 : countWheel 9417 512 = 59 := by decide +kernel

private theorem pc19 : Nat.count Nat.Prime 9929 = 1223 :=
  wheel_step (a := 9417) (b := 512) (sa := 1164)
    (sb := 59) (by decide) (by decide) pc18 pcBlock19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock20 : countWheel 9929 512 = 54 := by decide +kernel

private theorem pc20 : Nat.count Nat.Prime 10441 = 1277 :=
  wheel_step (a := 9929) (b := 512) (sa := 1223)
    (sb := 54) (by decide) (by decide) pc19 pcBlock20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock21 : countWheel 10441 512 = 53 := by decide +kernel

private theorem pc21 : Nat.count Nat.Prime 10953 = 1330 :=
  wheel_step (a := 10441) (b := 512) (sa := 1277)
    (sb := 53) (by decide) (by decide) pc20 pcBlock21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock22 : countWheel 10953 512 = 51 := by decide +kernel

private theorem pc22 : Nat.count Nat.Prime 11465 = 1381 :=
  wheel_step (a := 10953) (b := 512) (sa := 1330)
    (sb := 51) (by decide) (by decide) pc21 pcBlock22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock23 : countWheel 11465 512 = 55 := by decide +kernel

private theorem pc23 : Nat.count Nat.Prime 11977 = 1436 :=
  wheel_step (a := 11465) (b := 512) (sa := 1381)
    (sb := 55) (by decide) (by decide) pc22 pcBlock23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock24 : countWheel 11977 512 = 54 := by decide +kernel

private theorem pc24 : Nat.count Nat.Prime 12489 = 1490 :=
  wheel_step (a := 11977) (b := 512) (sa := 1436)
    (sb := 54) (by decide) (by decide) pc23 pcBlock24

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock25 : countWheel 12489 512 = 57 := by decide +kernel

private theorem pc25 : Nat.count Nat.Prime 13001 = 1547 :=
  wheel_step (a := 12489) (b := 512) (sa := 1490)
    (sb := 57) (by decide) (by decide) pc24 pcBlock25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock26 : countWheel 13001 512 = 53 := by decide +kernel

private theorem pc26 : Nat.count Nat.Prime 13513 = 1600 :=
  wheel_step (a := 13001) (b := 512) (sa := 1547)
    (sb := 53) (by decide) (by decide) pc25 pcBlock26

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock27 : countWheel 13513 512 = 54 := by decide +kernel

private theorem pc27 : Nat.count Nat.Prime 14025 = 1654 :=
  wheel_step (a := 13513) (b := 512) (sa := 1600)
    (sb := 54) (by decide) (by decide) pc26 pcBlock27

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock28 : countWheel 14025 512 = 47 := by decide +kernel

private theorem pc28 : Nat.count Nat.Prime 14537 = 1701 :=
  wheel_step (a := 14025) (b := 512) (sa := 1654)
    (sb := 47) (by decide) (by decide) pc27 pcBlock28

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock29 : countWheel 14537 512 = 56 := by decide +kernel

private theorem pc29 : Nat.count Nat.Prime 15049 = 1757 :=
  wheel_step (a := 14537) (b := 512) (sa := 1701)
    (sb := 56) (by decide) (by decide) pc28 pcBlock29

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock30 : countWheel 15049 512 = 58 := by decide +kernel

private theorem pc30 : Nat.count Nat.Prime 15561 = 1815 :=
  wheel_step (a := 15049) (b := 512) (sa := 1757)
    (sb := 58) (by decide) (by decide) pc29 pcBlock30

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock31 : countWheel 15561 512 = 55 := by decide +kernel

private theorem pc31 : Nat.count Nat.Prime 16073 = 1870 :=
  wheel_step (a := 15561) (b := 512) (sa := 1815)
    (sb := 55) (by decide) (by decide) pc30 pcBlock31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock32 : countWheel 16073 512 = 49 := by decide +kernel

private theorem pc32 : Nat.count Nat.Prime 16585 = 1919 :=
  wheel_step (a := 16073) (b := 512) (sa := 1870)
    (sb := 49) (by decide) (by decide) pc31 pcBlock32

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock33 : countWheel 16585 512 = 51 := by decide +kernel

private theorem pc33 : Nat.count Nat.Prime 17097 = 1970 :=
  wheel_step (a := 16585) (b := 512) (sa := 1919)
    (sb := 51) (by decide) (by decide) pc32 pcBlock33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock34 : countWheel 17097 512 = 54 := by decide +kernel

private theorem pc34 : Nat.count Nat.Prime 17609 = 2024 :=
  wheel_step (a := 17097) (b := 512) (sa := 1970)
    (sb := 54) (by decide) (by decide) pc33 pcBlock34

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock35 : countWheel 17609 512 = 51 := by decide +kernel

private theorem pc35 : Nat.count Nat.Prime 18121 = 2075 :=
  wheel_step (a := 17609) (b := 512) (sa := 2024)
    (sb := 51) (by decide) (by decide) pc34 pcBlock35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock36 : countWheel 18121 512 = 54 := by decide +kernel

private theorem pc36 : Nat.count Nat.Prime 18633 = 2129 :=
  wheel_step (a := 18121) (b := 512) (sa := 2075)
    (sb := 54) (by decide) (by decide) pc35 pcBlock36

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock37 : countWheel 18633 512 = 43 := by decide +kernel

private theorem pc37 : Nat.count Nat.Prime 19145 = 2172 :=
  wheel_step (a := 18633) (b := 512) (sa := 2129)
    (sb := 43) (by decide) (by decide) pc36 pcBlock37

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock38 : countWheel 19145 512 = 53 := by decide +kernel

private theorem pc38 : Nat.count Nat.Prime 19657 = 2225 :=
  wheel_step (a := 19145) (b := 512) (sa := 2172)
    (sb := 53) (by decide) (by decide) pc37 pcBlock38

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock39 : countWheel 19657 512 = 56 := by decide +kernel

private theorem pc39 : Nat.count Nat.Prime 20169 = 2281 :=
  wheel_step (a := 19657) (b := 512) (sa := 2225)
    (sb := 56) (by decide) (by decide) pc38 pcBlock39

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock40 : countWheel 20169 512 = 47 := by decide +kernel

private theorem pc40 : Nat.count Nat.Prime 20681 = 2328 :=
  wheel_step (a := 20169) (b := 512) (sa := 2281)
    (sb := 47) (by decide) (by decide) pc39 pcBlock40

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock41 : countWheel 20681 512 = 55 := by decide +kernel

private theorem pc41 : Nat.count Nat.Prime 21193 = 2383 :=
  wheel_step (a := 20681) (b := 512) (sa := 2328)
    (sb := 55) (by decide) (by decide) pc40 pcBlock41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock42 : countWheel 21193 512 = 52 := by decide +kernel

private theorem pc42 : Nat.count Nat.Prime 21705 = 2435 :=
  wheel_step (a := 21193) (b := 512) (sa := 2383)
    (sb := 52) (by decide) (by decide) pc41 pcBlock42

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock43 : countWheel 21705 512 = 54 := by decide +kernel

private theorem pc43 : Nat.count Nat.Prime 22217 = 2489 :=
  wheel_step (a := 21705) (b := 512) (sa := 2435)
    (sb := 54) (by decide) (by decide) pc42 pcBlock43

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock44 : countWheel 22217 512 = 51 := by decide +kernel

private theorem pc44 : Nat.count Nat.Prime 22729 = 2540 :=
  wheel_step (a := 22217) (b := 512) (sa := 2489)
    (sb := 51) (by decide) (by decide) pc43 pcBlock44

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock45 : countWheel 22729 512 = 52 := by decide +kernel

private theorem pc45 : Nat.count Nat.Prime 23241 = 2592 :=
  wheel_step (a := 22729) (b := 512) (sa := 2540)
    (sb := 52) (by decide) (by decide) pc44 pcBlock45

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock46 : countWheel 23241 512 = 49 := by decide +kernel

private theorem pc46 : Nat.count Nat.Prime 23753 = 2641 :=
  wheel_step (a := 23241) (b := 512) (sa := 2592)
    (sb := 49) (by decide) (by decide) pc45 pcBlock46

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock47 : countWheel 23753 512 = 58 := by decide +kernel

private theorem pc47 : Nat.count Nat.Prime 24265 = 2699 :=
  wheel_step (a := 23753) (b := 512) (sa := 2641)
    (sb := 58) (by decide) (by decide) pc46 pcBlock47

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock48 : countWheel 24265 512 = 41 := by decide +kernel

private theorem pc48 : Nat.count Nat.Prime 24777 = 2740 :=
  wheel_step (a := 24265) (b := 512) (sa := 2699)
    (sb := 41) (by decide) (by decide) pc47 pcBlock48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock49 : countWheel 24777 512 = 48 := by decide +kernel

private theorem pc49 : Nat.count Nat.Prime 25289 = 2788 :=
  wheel_step (a := 24777) (b := 512) (sa := 2740)
    (sb := 48) (by decide) (by decide) pc48 pcBlock49

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock50 : countWheel 25289 512 = 52 := by decide +kernel

private theorem pc50 : Nat.count Nat.Prime 25801 = 2840 :=
  wheel_step (a := 25289) (b := 512) (sa := 2788)
    (sb := 52) (by decide) (by decide) pc49 pcBlock50

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock51 : countWheel 25801 512 = 51 := by decide +kernel

private theorem pc51 : Nat.count Nat.Prime 26313 = 2891 :=
  wheel_step (a := 25801) (b := 512) (sa := 2840)
    (sb := 51) (by decide) (by decide) pc50 pcBlock51

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock52 : countWheel 26313 512 = 51 := by decide +kernel

private theorem pc52 : Nat.count Nat.Prime 26825 = 2942 :=
  wheel_step (a := 26313) (b := 512) (sa := 2891)
    (sb := 51) (by decide) (by decide) pc51 pcBlock52

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock53 : countWheel 26825 512 = 48 := by decide +kernel

private theorem pc53 : Nat.count Nat.Prime 27337 = 2990 :=
  wheel_step (a := 26825) (b := 512) (sa := 2942)
    (sb := 48) (by decide) (by decide) pc52 pcBlock53

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock54 : countWheel 27337 512 = 51 := by decide +kernel

private theorem pc54 : Nat.count Nat.Prime 27849 = 3041 :=
  wheel_step (a := 27337) (b := 512) (sa := 2990)
    (sb := 51) (by decide) (by decide) pc53 pcBlock54

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock55 : countWheel 27849 512 = 46 := by decide +kernel

private theorem pc55 : Nat.count Nat.Prime 28361 = 3087 :=
  wheel_step (a := 27849) (b := 512) (sa := 3041)
    (sb := 46) (by decide) (by decide) pc54 pcBlock55

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock56 : countWheel 28361 512 = 57 := by decide +kernel

private theorem pc56 : Nat.count Nat.Prime 28873 = 3144 :=
  wheel_step (a := 28361) (b := 512) (sa := 3087)
    (sb := 57) (by decide) (by decide) pc55 pcBlock56

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock57 : countWheel 28873 512 = 47 := by decide +kernel

private theorem pc57 : Nat.count Nat.Prime 29385 = 3191 :=
  wheel_step (a := 28873) (b := 512) (sa := 3144)
    (sb := 47) (by decide) (by decide) pc56 pcBlock57

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock58 : countWheel 29385 512 = 47 := by decide +kernel

private theorem pc58 : Nat.count Nat.Prime 29897 = 3238 :=
  wheel_step (a := 29385) (b := 512) (sa := 3191)
    (sb := 47) (by decide) (by decide) pc57 pcBlock58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock59 : countWheel 29897 512 = 47 := by decide +kernel

private theorem pc59 : Nat.count Nat.Prime 30409 = 3285 :=
  wheel_step (a := 29897) (b := 512) (sa := 3238)
    (sb := 47) (by decide) (by decide) pc58 pcBlock59

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock60 : countWheel 30409 512 = 48 := by decide +kernel

private theorem pc60 : Nat.count Nat.Prime 30921 = 3333 :=
  wheel_step (a := 30409) (b := 512) (sa := 3285)
    (sb := 48) (by decide) (by decide) pc59 pcBlock60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock61 : countWheel 30921 512 = 52 := by decide +kernel

private theorem pc61 : Nat.count Nat.Prime 31433 = 3385 :=
  wheel_step (a := 30921) (b := 512) (sa := 3333)
    (sb := 52) (by decide) (by decide) pc60 pcBlock61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock62 : countWheel 31433 512 = 42 := by decide +kernel

private theorem pc62 : Nat.count Nat.Prime 31945 = 3427 :=
  wheel_step (a := 31433) (b := 512) (sa := 3385)
    (sb := 42) (by decide) (by decide) pc61 pcBlock62

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pcBlock63 : countWheel 31945 13 = 1 := by decide +kernel

private theorem pc63 : Nat.count Nat.Prime 31958 = 3428 :=
  wheel_step (a := 31945) (b := 13) (sa := 3427)
    (sb := 1) (by decide) (by decide) pc62 pcBlock63


end A365400Lower

namespace A365400Propagation

open OMA.S_oeis_a365400

private theorem totient_le_of_pairwise {l : List ℕ}
    (h : l.Pairwise fun i j => i < j ∧ (i + 1).totient ≤ (j + 1).totient)
    {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (hij : i < j) :
    (i + 1).totient ≤ (j + 1).totient := by
  induction l with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hi with rfl | hit
    · exact (hk j ((List.mem_cons.mp hj).resolve_left (by omega))).2
    · rcases List.mem_cons.mp hj with rfl | hjt
      · exact (not_lt_of_ge (hk i hit).1.le hij).elim
      · exact ih hks hit hjt

private theorem card_le_lnds {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range n) (hdec : phiNondec s) : s.card ≤ phiLNDS n := by
  classical
  unfold phiLNDS
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hdec⟩)

/-- At a prime `k+1`, appending index `k` preserves nondecreasing totients. -/
private theorem nondec_insert_prime {s : Finset ℕ} {k : ℕ}
    (hs : s ⊆ Finset.range k) (hdec : phiNondec s) (hp : (k + 1).Prime) :
    phiNondec (insert k s) := by
  intro i j hi hj hij
  rcases Finset.mem_insert.mp hi with rfl | his
  · rcases Finset.mem_insert.mp hj with rfl | hjs
    · omega
    · have hlt := Finset.mem_range.mp (hs hjs)
      omega
  · rcases Finset.mem_insert.mp hj with rfl | hjs
    · rw [Nat.totient_prime hp, Nat.add_sub_cancel]
      exact (Nat.totient_le _).trans (by omega)
    · exact hdec i j his hjs hij

/-- Starting with a feasible subsequence at `m`, append one position for every later prime. -/
theorem extend_finset {m c : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hdec : phiNondec s) (hlen : Nat.primeCounting m + c ≤ s.card) :
    ∀ n : ℕ, m ≤ n → Nat.primeCounting n + c ≤ phiLNDS n := by
  have witnesses : ∀ n : ℕ, m ≤ n →
      ∃ t : Finset ℕ, t ⊆ Finset.range n ∧ phiNondec t ∧ Nat.primeCounting n + c ≤ t.card := by
    intro n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨s, hs, hdec, hlen⟩
    | succ k _ ih =>
      obtain ⟨t, htk, htd, htc⟩ := ih
      have count_step : Nat.primeCounting (k + 1) = Nat.primeCounting k +
          (if (k + 1).Prime then 1 else 0) := by
        exact Nat.count_succ Nat.Prime (k + 1)
      have hts : t ⊆ Finset.range (k + 1) := htk.trans (Finset.range_mono (Nat.le_succ k))
      by_cases hp : (k + 1).Prime
      · refine ⟨insert k t, ?_, nondec_insert_prime htk htd hp, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
          · exact hts hi
        · have hk : k ∉ t := fun ht => (Nat.lt_irrefl k) (Finset.mem_range.mp (htk ht))
          rw [count_step, if_pos hp, Finset.card_insert_of_notMem hk]
          omega
      · exact ⟨t, hts, htd, by simpa [count_step, hp] using htc⟩
  intro n hn
  obtain ⟨t, htn, htd, htc⟩ := witnesses n hn
  exact htc.trans (card_le_lnds htn htd)

/-- A certified initial list and prime count give a lower bound with constant excess. -/
theorem extend_witness {m primes c : ℕ} {l : List ℕ}
    (hchain : l.Pairwise fun i j => i < j ∧ (i + 1).totient ≤ (j + 1).totient)
    (hbound : ∀ i ∈ l, i < m) (hlen : l.length = primes + c)
    (hcount : Nat.count Nat.Prime (m + 1) = primes) :
    ∀ n : ℕ, m ≤ n → Nat.primeCounting n + c ≤ phiLNDS n := by
  have hnodup : l.Nodup := hchain.imp (fun h => h.1.ne)
  refine extend_finset l.toFinset (fun i hi => Finset.mem_range.mpr (hbound i ?_)) ?_ ?_
  · exact List.mem_toFinset.mp hi
  · intro i j hi hj hij
    exact totient_le_of_pairwise hchain (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) hij
  · rw [List.toFinset_card_of_nodup hnodup, hlen]
    exact Nat.le_of_eq (congrArg (· + c) hcount)

/-- Specialization to the initial witness for A365400. -/
theorem lower_bound {l : List ℕ} (hlen : l.length = 3492)
    (hchain : l.Pairwise fun i j => i < j ∧ (i + 1).totient ≤ (j + 1).totient)
    (hbound : ∀ i ∈ l, i < 31957)
    (hcount : Nat.count Nat.Prime 31958 = 3428) :
    ∀ n : ℕ, 31957 ≤ n → Nat.primeCounting n + 64 ≤ phiLNDS n :=
  extend_witness (m := 31957) (primes := 3428) (c := 64) hchain hbound hlen hcount

end A365400Propagation

open A365400Lower

theorem OMA.solution : OMA.R_oeis_a365400_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hlen, _, hs, hbound⟩ := suffix0Facts
  have hchain : suffix0.Pairwise fun i j => i < j ∧ (i+1).totient ≤ (j+1).totient :=
    (List.isChain_iff_pairwise.mp hs).imp (by simp only [up, fastPhi_eq]; exact fun h => h)
  exact A365400Propagation.lower_bound hlen hchain hbound pc63 n hn
