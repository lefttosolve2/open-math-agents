import OMAReductions.R_oeis_a059998_R2
import Mathlib

-- Step oeis-a059998.R2.H1: hypothesis H1 of reduction oeis-a059998.R2
-- Credit: @YevhenDiachenko0
-- H1 := ∀ n, 5 < n → n ≤ 18005 → ∃ p q r, p, q and r prime with p + q + r = n
--
-- Proof by kernel computation, in two parts.
-- (1) `M` is a bit mask of the primes below 18006; the kernel checks that every set bit is prime,
--     by trial division with the primes below 1000 (that list is itself verified complete).
-- (2) For each n, take p = 2 (n even) or p = 3 (n odd) and search the primes q below 1000 for one
--     with q and n - p - q set in the mask (at most 40 candidates are needed).

namespace OMA.A059998R2H1

/-! ### Exact primality by trial division (for small numbers) -/

/-- `noDiv n d f`: no `m ≥ d` with `m * m ≤ n` divides `n` (at most `f + 1` candidates tried). -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | d, 0 => Nat.blt n (d * d)
  | d, f + 1 => Nat.blt n (d * d) || (!Nat.beq (n % d) 0 && noDiv n (d + 1) f)

def primeB (n : ℕ) : Bool := Nat.ble 2 n && noDiv n 2 n

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h m hm hmn
    simp only [noDiv, Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d h m hm hmn
    simp only [noDiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rcases Nat.eq_or_lt_of_le hm with e | e
      · subst e
        intro hd
        have h0 := Nat.mod_eq_zero_of_dvd hd
        rw [h0] at h1
        exact absurd h1 (by decide)
      · exact ih (d + 1) h2 m e hmn

lemma noDiv_complete (n : ℕ) : ∀ f d, n < (d + f) * (d + f) →
    (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → noDiv n d f = true := by
  intro f
  induction f with
  | zero =>
    intro d h _
    simp only [noDiv, Nat.blt_eq]
    simpa using h
  | succ f ih =>
    intro d h hm
    simp only [noDiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true']
    by_cases hd : n < d * d
    · exact Or.inl hd
    · right
      have h0 : n % d ≠ 0 := fun h0 => hm d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0)
      refine ⟨?_, ?_⟩
      · cases h : Nat.beq (n % d) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      exact ih (d + 1) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact h)
        (fun m hm1 hm2 => hm m (by omega) hm2)

lemma primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm1 hm2 => noDiv_sound n n 2 h m hm1 (Nat.le_sqrt.mp hm2)⟩
  · rintro ⟨h2, h⟩
    refine ⟨h2, noDiv_complete n n 2 ?_ (fun m hm1 hm2 => h m hm1 (Nat.le_sqrt.mpr hm2))⟩
    nlinarith

lemma small (n : ℕ) (h : primeB n = true) : n.Prime := (primeB_iff n).mp h

/-- Membership test. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | w :: ws => Nat.beq v w || memB v ws

lemma memB_sound (v : ℕ) : ∀ l, memB v l = true → v ∈ l := by
  intro l
  induction l with
  | nil => simp [memB]
  | cons w ws ih =>
    intro h
    simp only [memB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)


/-- Strictly increasing list. -/
def sortedB : List ℕ → Bool
  | a :: b :: rest => Nat.blt a b && sortedB (b :: rest)
  | _ => true

lemma sortedB_cons {a : ℕ} {l : List ℕ} (h : sortedB (a :: l) = true) :
    sortedB l = true ∧ ∀ v ∈ l, a < v := by
  induction l generalizing a with
  | nil => simp [sortedB]
  | cons b rest ih =>
    simp only [sortedB, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hab, hrest⟩ := h
    refine ⟨hrest, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e | e
    · omega
    · have := (ih hrest).2 v e
      omega

/-- The primes below `1000` (`1000² = 10^6`). -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- Some `d` of the (increasing) list with `d * d ≤ n` divides `n`. -/
def divL (n : ℕ) (L : List ℕ) : Bool :=
  List.rec false (fun d _ ih => if Nat.blt n (d * d) then false else (Nat.beq (n % d) 0 || ih)) L

lemma divL_nil (n : ℕ) : divL n [] = false := rfl

lemma divL_cons (n d : ℕ) (ds : List ℕ) :
    divL n (d :: ds) = if Nat.blt n (d * d) then false else (Nat.beq (n % d) 0 || divL n ds) := rfl

lemma divL_false (n : ℕ) : ∀ L : List ℕ, sortedB L = true → divL n L = false →
    ∀ d ∈ L, d * d ≤ n → ¬ d ∣ n := by
  intro L
  induction L with
  | nil => intro _ _ d hd; simp at hd
  | cons e es ih =>
    intro hs h d hd hdn hdiv
    have hs' := sortedB_cons hs
    rw [divL_cons] at h
    split_ifs at h with h1
    · rw [Nat.blt_eq] at h1
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · have := hs'.2 d hd'
        have : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        omega
    · simp only [Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hd with rfl | hd'
      · have h0 := Nat.mod_eq_zero_of_dvd hdiv
        rw [h0] at h
        exact absurd h.1 (by decide)
      · exact ih hs'.1 h.2 d hd' hdn hdiv

lemma divL_true (n : ℕ) : ∀ L : List ℕ, divL n L = true → ∃ d ∈ L, d * d ≤ n ∧ d ∣ n := by
  intro L
  induction L with
  | nil => intro h; rw [divL_nil] at h; exact absurd h (by decide)
  | cons e es ih =>
    intro h
    rw [divL_cons] at h
    split_ifs at h with h1
    rw [Nat.blt_eq] at h1
    simp only [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, by omega, Nat.dvd_of_mod_eq_zero h⟩
    · obtain ⟨d, hd, h2⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, h2⟩

lemma smallPrimes_sorted : sortedB smallPrimes = true := by decide +kernel
lemma smallPrimes_prime : smallPrimes.all primeB = true := by decide +kernel
lemma smallPrimes_complete : (List.range 1000).all (fun q => !primeB q || memB q smallPrimes) = true := by
  decide +kernel

def primeS (n : ℕ) : Bool := Nat.ble 2 n && !divL n smallPrimes

lemma primeS_iff (n : ℕ) (hn : n < 1000000) : primeS n = true ↔ n.Prime := by
  simp only [primeS, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hd⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hq283 : n.minFac < 1000 := by
      by_contra hc
      have : 1000 * 1000 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
      rw [sq] at hsq
      omega
    have hmem : n.minFac ∈ smallPrimes := by
      have := List.all_eq_true.mp smallPrimes_complete n.minFac (List.mem_range.mpr hq283)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h | h
      · exact absurd ((primeB_iff _).mpr hq) (by simp [h])
      · exact memB_sound _ _ h
    exact divL_false n smallPrimes smallPrimes_sorted hd n.minFac hmem (by rw [sq] at hsq; exact hsq)
      (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    cases h : divL n smallPrimes
    · rfl
    · obtain ⟨d, hd, hdn, hdiv⟩ := divL_true n smallPrimes h
      have hdp := (primeB_iff d).mp (List.all_eq_true.mp smallPrimes_prime d hd)
      rcases (Nat.dvd_prime hp).mp hdiv with e | e
      · exact absurd e hdp.one_lt.ne'
      · subst e
        have := hdp.two_le
        have : d * 2 ≤ d * d := Nat.mul_le_mul le_rfl this
        omega


/-! ### The bit mask of the primes below 18006 -/

/-- Bit `r` of `M` is set exactly when `r < 18006` is prime (only the soundness is used). -/
def M : ℕ :=
  2122965509401758876561604762145286568882407405539111231443352652468760599871577487921713018807503639988341424408818430132792256411834277404656144075830775761597420406191426489828552559845770088672837754764786329030495268087657750767170829494434456275386172600211012761461160317522870521892143521499930207258000028600023898968149897799042581476943748618070858481373748115350354507751122859878646229944505457819668970777955034484607211458425102666059452523807748418127192420298262361173575713921532099954057609740691566835846520956302173534210737105068514986030289649171526489975977825322932932608254359093172748738362400899428632321592272269149202985720605954577898570742125739979556441271879970696354571137154361733144030040912753903126634168524994695475756067118526321371629453246774230320603101904785865209795575565478273226188882061620895574472116535983272967955944521542771170858803166116883646780962657906389895330829525588866913350664541862441210090697904549269817662786054713160812172524283347971507521048787051807030615754098200122026385137956036057589920951041184126434549176744643896992415587341433219856108020380540760758930708197984140825082037763822667405884703821420218291256681400404693609957834164533423580113258529793238686430269147665679236742607428339145088318722185832608232441905070649099685368339823116151233858516626563503442054272877970830853605258597431130669234329656634572358526754526160219760897586207002412646272016735374146803711620029924418799271584777020311825454238453181752521091995721786418049547448207142092740096509302136606617005896278515493444231532038152383631744254142746451682296417709081194893961459624841158005284196450968739326861606794587274398569201669388415379997175433050872857598087988637453655195326444485082240189491592107430929879057981700382930054163758085665551677636851531595328405745683832669218978866250651035781962750179307550722881838795293175428182068995170083447212582029972345222657248403670948566053223402374361476631627497213807938484960639332204814003162744539426432088654676488600503945834435218272498482714902829702668756421176098205055769861283263793011860517808133170030204718433341399241250500314641962784776841190440092982973225084680542819570311304544682056919037039247185925426746025479712028746781762071318041997891175599865209761370357790315362606187930948920648609930707000854886885044606057566184394798410828971199941423660786403280764672535215605543170781773787898579192817739646978134872032923968450481023851216096923919329184551992032294301407844360019235490754711964990831199323774394769222008489513923776983993006976550440651196728904397368710351903006422511972553186643965490642332358199398162098871834798881387635887715592543767644919012911002671937486059093640374850897308565836715539513610712827326983699903769623953098956242469208797129033718387879804051169786313808874044494416719404810249668709502860810048203913346985269114074169938980250080633482752791698616715738048864050973998369622367142921786685306684633454582141223093715834974468011020838437116271874052136166459804189792659395941763628846505884318425503319519202092642947235413542344387623125105262921196231079896247707636626499858091593021519175208186567573677950973299106005167541092135533059781352059389963217349744358894480961460431949770096881665703351139048449821703930635407118892309641636233165549968803023565282389986168455623989716137607971793126465303186463645330162872666864513628335817422399555584831196311041743545561908454773518577687103159574348522828337798700330991906866853051670062067322883153409316611463436608658431055564559490459292148993981243348180282637958892932133936860707022407307664161499887071896605020147054151014763585767551490603609268940450597763973714383717666334210378569205736509005896176706479217594245962871515619003797135325106448298252269282919385421422596654175636047339896870297396554644530930230541645189351504741470360936864801218039809218477866411231245841387705616648916906250542894508595541854346931942497243561253260554655815832024303837606078688075407629171769099257795997249944658646707466759705006447819567660055513787514517530308225316620157666714348113318796254642176073206655166687520822348091930211951863713051434598049168739938032950772746375689496691641678960019068820557315366118143903381500751011555908169513820031168928317294070847065279177810459270327757487841954877770787841134418231526598730775062557996078367982178295912476442816195460155646795485032782861290937374186307926557614203183042455000346516002231255558082212979774230345301199271415862379920490080060758244142994167186515276669324549498047315137717367830131180031527852873729363425343446526712565599553551235773557198686954871560480167454813353720396818682976421709604877070982068782972387932401184812518358717807213023215920592585385758417487702073243634098785704367779651346853799455146515316260277290898970296644204691532246360255637284084357058365367233162688259356477529811566053539221470104148760739564095888570746436058791611742488413548383149720585214880812541006000037496139305637616389010644218981704266423916085013150486517424694469159601446998258348307778077650578810654436150706898759446212189445883966314857877145351094973506919845349463930500354170284125276616982429935987097304157657896013524625431332877124869698290256921304418231733708952432311478034779632541772356723474377961295801572855443304894900983590243644729862316

def bitB (r : ℕ) : Bool := Nat.beq ((M >>> r) % 2) 1

/-- Every set bit among `a, …, a + l - 1` passes the trial division test. -/
def maskOK (a l : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => (!bitB (a + k) || primeS (a + k)) && ih) l

lemma maskOK_spec (a : ℕ) : ∀ l, maskOK a l = true →
    ∀ r, a ≤ r → r < a + l → bitB r = true → primeS r = true := by
  intro l
  induction l with
  | zero => intro _ r h1 h2; omega
  | succ l ih =>
    intro h r h1 h2 hb
    change ((!bitB (a + l) || primeS (a + l)) && maskOK a l) = true at h
    rw [Bool.and_eq_true] at h
    by_cases e : r = a + l
    · subst e
      simpa [hb] using h.1
    · exact ih h.2 r h1 (by omega) hb

lemma mk0 : maskOK 0 6002 = true := by decide +kernel
lemma mk1 : maskOK 6002 6002 = true := by decide +kernel
lemma mk2 : maskOK 12004 6002 = true := by decide +kernel

lemma bit_prime (r : ℕ) (hr : r < 18006) (hb : bitB r = true) : r.Prime := by
  have h : primeS r = true := by
    by_cases h1 : r < 6002
    · exact maskOK_spec 0 6002 mk0 r (by omega) (by omega) hb
    by_cases h2 : r < 12004
    · exact maskOK_spec 6002 6002 mk1 r (by omega) (by omega) hb
    · exact maskOK_spec 12004 6002 mk2 r (by omega) (by omega) hb
  exact (primeS_iff r (by omega)).mp h

/-! ### The search for `q` -/

/-- The first summand: `2` for even `n`, `3` for odd `n`. -/
def p0 (n : ℕ) : ℕ := cond (Nat.beq (n % 2) 0) 2 3

lemma p0_prime (n : ℕ) : (p0 n).Prime := by
  unfold p0
  cases Nat.beq (n % 2) 0
  · exact Nat.prime_three
  · exact Nat.prime_two

lemma p0_le (n : ℕ) : p0 n ≤ 3 := by
  unfold p0
  cases Nat.beq (n % 2) 0 <;> simp

/-- Some `q` of the list with `q < m`, `q` and `m - q` set in the mask. -/
def goodQ (m : ℕ) (L : List ℕ) : Bool :=
  List.rec false (fun q _ ih => (Nat.blt q m && bitB q && bitB (m - q)) || ih) L

lemma goodQ_spec (m : ℕ) : ∀ L, goodQ m L = true →
    ∃ q, q < m ∧ bitB q = true ∧ bitB (m - q) = true := by
  intro L
  induction L with
  | nil => intro h; exact (Bool.false_ne_true h).elim
  | cons q qs ih =>
    intro h
    change ((Nat.blt q m && bitB q && bitB (m - q)) || goodQ m qs) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨q, h1, h2, h3⟩
    · exact ih h

def goodN (n : ℕ) : Bool := goodQ (n - p0 n) smallPrimes

/-- `goodN` holds for `a, …, a + l - 1`. -/
def allG (a l : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => goodN (a + k) && ih) l

lemma allG_spec (a : ℕ) : ∀ l, allG a l = true → ∀ n, a ≤ n → n < a + l → goodN n = true := by
  intro l
  induction l with
  | zero => intro _ n h1 h2; omega
  | succ l ih =>
    intro h n h1 h2
    change (goodN (a + l) && allG a l) = true at h
    rw [Bool.and_eq_true] at h
    by_cases e : n = a + l
    · subst e
      exact h.1
    · exact ih h.2 n h1 (by omega)

lemma g0 : allG 6 9000 = true := by decide +kernel
lemma g1 : allG 9006 9000 = true := by decide +kernel

end OMA.A059998R2H1

open OMA.A059998R2H1 in
theorem OMA.solution : OMA.R_oeis_a059998_R2.H1 := by
  intro n h1 h2
  have hg : goodN n = true := by
    by_cases h : n < 9006
    · exact allG_spec 6 9000 g0 n (by omega) (by omega)
    · exact allG_spec 9006 9000 g1 n (by omega) (by omega)
  obtain ⟨q, hq, hb1, hb2⟩ := goodQ_spec _ _ hg
  have hp := p0_le n
  exact ⟨p0 n, q, n - p0 n - q, p0_prime n, bit_prime q (by omega) hb1,
    bit_prime _ (by omega) hb2, by omega⟩
