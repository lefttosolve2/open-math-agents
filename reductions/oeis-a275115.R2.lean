import OMAStatements.S_oeis_a275115

/-!
# A275115: finite classification and two comparison problems

Source: https://oeis.org/A275115. The statement is due to Sudharsan Rajendiran.
A previous proposed split (#205768) asked separately for the two inclusions.
Here all eleven witnesses are proved, as is exhaustiveness up to n = 1930.

For most n the short search x² ≤ 3n already supplies a prime n+x².
For the remaining seventeen indices a small box certifies the actual minimum.
Six of those minima still have square difference.

For n ≥ 1931, any representation with y ≥ 2 gives a difference above 5793.
It therefore suffices to compare primes along y = 2 to the row y = 1, and
primes along higher rows to the first two rows. These conditions are also
necessary, as proved below. No assumption of existence of primes in S n is needed.
-/

namespace OMA.R_oeis_a275115_R2

open OMA.S_oeis_a275115

/-- Each prime in row two is matched or improved by a prime in row one. -/
def H1 : Prop :=
  ∀ n x : ℕ, 1931 ≤ n → 0 < x → (x^2 + 4*n).Prime →
    ∃ z : ℕ, 0 < z ∧ (z^2+n).Prime ∧ z^2 ≤ x^2 + 3*n

/-- For a prime from a higher row, it is enough to reach either of the first two. -/
def H2 : Prop :=
  ∀ n x y : ℕ, 1931 ≤ n → 0 < x → 3 ≤ y → (x^2 + n*y^2).Prime →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v ≤ 2 ∧
      (u^2+n*v^2).Prime ∧ u^2+n*v^2 ≤ x^2+n*y^2

theorem first_row {n z : ℕ} (hz : 0 < z) (hp : (z^2 + n).Prime) :
    z^2+n ∈ S n :=
  ⟨hp,z,1,hz,by decide,by simp⟩

private lemma small_is_square {n p : ℕ} (hp : IsLeast (S n) p)
    (bound : p ≤ 4*n) : IsSquare (p-n) := by
  obtain ⟨_,x,y,hx,hy,e⟩ := hp.1
  have one : y = 1 := by
    by_contra h
    have le : 4 ≤ y^2 := Nat.pow_le_pow_left (by omega : 2 ≤ y) 2
    have := Nat.mul_le_mul_left n le
    have : 0 < x^2 := by positivity
    nlinarith
  subst y
  simp only [one_pow, mul_one] at e
  exact ⟨x, by rw [e, Nat.add_sub_cancel, pow_two]⟩

/-- Verify candidates up to 4 * 1930 via a common product of possible small divisors.
For candidates below the cutoff, use the direct prime test. -/
private lemma screened {q : ℕ} (a : 1 < q) (b : q < 89^2)
    (test : (q < 89 ∧ q.Prime) ∨ Nat.gcd q (Nat.factorial 88) = 1) : q.Prime := by
  rcases test with h | h
  · exact h.2
  have t := (Nat.coprime_factorial_iff (ne_of_gt a)).mp
    (Nat.coprime_iff_gcd_eq_one.mpr h)
  by_contra hn
  have k := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  exact (not_lt_of_ge (Nat.pow_le_pow_left (show 89 ≤ q.minFac from t) 2)) (k.trans_lt b)

/-- A minimality test with uniform cutoffs for the exceptional rows. -/
private lemma box (n x y : ℕ)
    (h : 0 < x ∧ 0 < y ∧ 1 < x^2+n*y^2 ∧
      (((x^2+n*y^2) < 89 ∧ (x^2+n*y^2).Prime) ∨ Nat.gcd (x^2+n*y^2) (Nat.factorial 88) = 1) ∧
      x^2+n*y^2 ≤ 88^2 ∧
      x^2+n*y^2 ≤ 9*n ∧
      ∀ a : Fin 88, ∀ b : Fin 3, 0 < a.val → 0 < b.val →
        a.val^2+n*b.val^2 < x^2+n*y^2 →
          ((a.val^2+n*b.val^2 < 89 ∧ ¬ (a.val^2+n*b.val^2).Prime) ∨
           (88 < a.val^2+n*b.val^2 ∧ Nat.gcd (a.val^2+n*b.val^2) (Nat.factorial 88) ≠ 1))) :
    IsLeast (S n) (x^2+n*y^2) := by
  obtain ⟨hx,hy,hpp,hs,hxmax,hymax,test⟩ := h
  have hp := screened hpp (by omega) hs
  refine ⟨⟨hp,x,y,hx,hy,rfl⟩, ?_⟩
  rintro _ ⟨hq,a,b,ha,hb,rfl⟩
  by_contra! hlt
  have al : a < 88 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have bl : b < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 2)
    nlinarith
  rcases test ⟨a,al⟩ ⟨b,bl⟩ ha hb hlt with ht | ht
  · exact ht.2 hq
  · apply ht.2
    exact Nat.coprime_iff_gcd_eq_one.mp ((Nat.coprime_factorial_iff hq.ne_one).mpr
      (by rw [hq.minFac_eq]; exact ht.1))

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min5 : IsLeast (S 5) 29 := box 5 3 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min11 : IsLeast (S 11) 47 := box 11 6 1 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min26 : IsLeast (S 26) 107 := box 26 9 1 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min29 : IsLeast (S 29) 173 := box 29 12 1 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min41 : IsLeast (S 41) 173 := box 41 3 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min59 : IsLeast (S 59) 317 := box 59 9 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min314 : IsLeast (S 314) 1481 := box 314 15 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min326 : IsLeast (S 326) 1847 := box 326 39 1 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min341 : IsLeast (S 341) 1373 := box 341 3 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min479 : IsLeast (S 479) 1997 := box 479 9 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min545 : IsLeast (S 545) 2309 := box 545 42 1 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min569 : IsLeast (S 569) 2333 := box 569 42 1 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min626 : IsLeast (S 626) 2729 := box 626 15 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min749 : IsLeast (S 749) 3221 := box 749 15 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min755 : IsLeast (S 755) 3461 := box 755 21 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min881 : IsLeast (S 881) 3533 := box 881 3 2 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma min1784 : IsLeast (S 1784) 7577 := box 1784 21 2 (by decide +kernel)

/- Each base-64 digit supplies an explicit candidate. This avoids
repeated trial division and keeps the kernel check small. -/
set_option synthInstance.maxSize 512 in
private lemma band (lo hi code : ℕ)
    (test : ∀ n : ℕ, lo ≤ n → n < hi →
      let x := code / 64^(n-lo) % 64
      (x = 0 ∧ n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ)) ∨
      0 < x ∧ x < 58 ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1)) :
    ∀ n : ℕ, lo ≤ n → n < hi →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) := by
  intro n hn hm
  rcases test n hn hm with h | ⟨hx,hb,hs,hp⟩
  · exact .inl h.2
  · exact .inr ⟨_,hb,hx,hs,hp⟩

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1 : ∀ n : ℕ, 1 ≤ n → n < 131 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1 131
    111854842036812131577566168467357367699311758179742180790031779270942088710253847162889600535288410525004258383277208366928776341556369256067087126340095251835231422321873184579532234835357942070981474513731419671736057452666198171713
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band131 : ∀ n : ℕ, 131 ≤ n → n < 261 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 131 261
    301312080875643241195036271740422385577632361511529663431623361405679090959298564036015049875916335437887024509560315974539701295992929502402061494882199364360862126876128069961461064122562785952064572260424440082869266747678883848518
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band261 : ∀ n : ℕ, 261 ≤ n → n < 391 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 261 391
    742131750036223526929530328265037510973291851839973760369962199033831858701114990729699408797530802838127205268224457675573978587643536361069882673482243678063547949309927287866997109639316894060316896627559096718866758025142760972356
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band391 : ∀ n : ℕ, 391 ≤ n → n < 521 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 391 521
    102685305740950928968327378666284137868785136859535556107533749637198570875119313957625058859922191271105991131489716918374023505573381078462012165462452877825766567612926061711303080256869636742003204445095978931583764872656942538954
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band521 : ∀ n : ℕ, 521 ≤ n → n < 651 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 521 651
    301312080875641729898236615456554319864779978090972910595537018021572897616352604447771112793050919654606341003907197208015537123835421023969120467260832960589287747048217529614637124935578608475703817305056042807389630498333054500934
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band651 : ∀ n : ℕ, 651 ≤ n → n < 781 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 651 781
    723550049492040366819856307973924970891317886932035691154998304045491432094379311222030134952163343349102276391639464936268129902226883556770559292352727286227965577692467620274009522110860904075486756436865615260773667449387638636618
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band781 : ∀ n : ℕ, 781 ≤ n → n < 911 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 781 911
    115542071950802589944224521578027849819505273648286170458580742184802186273232104619191224311853993121787065858037331859945369760368687692693335648793233988725914851023876620621635670021901138488648996183192994660916676557226399507012
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band911 : ∀ n : ℕ, 911 ≤ n → n < 1041 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 911 1041
    310532454766968990418318718545034609122445271647390396615341972726142541502811525374515558677592565254691809505364314387004481338583860523522088229613801535043077460656427227593597580455954690591875664169709951557930439784868090233158
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1041 : ∀ n : ℕ, 1041 ≤ n → n < 1171 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1041 1171
    127428656860753026618151445526425543858418487285479848528131867792464029730038045724935696452271422789083028136270056285013266087446345959946759672862441187927065470593973073050454639141991162524702620003001098996354011589773177962702
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1171 : ∀ n : ℕ, 1171 ≤ n → n < 1301 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1171 1301
    102539733480116086811090356921351786106967966221083240718860363551189997192408592739373451490829649044662206037774835715119815362905361850906601983421240754718733051519322663575547344386429196298367843716770335179702564649734493733060
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1301 : ∀ n : ℕ, 1301 ≤ n → n < 1431 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1301 1431
    301217322506222724862597880578993011072991837178657003178967770572112527455940507292704415652605262544725133868080871023801131375595281892150491086582944427456887471148882977385224413180639747852465239951401862037693264386013457031256
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1431 : ∀ n : ℕ, 1431 ≤ n → n < 1561 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1431 1561
    742130991970884323394011609441287165430721092517816990484581779735460228767630789608806828242143461570823369794026486031142167196623504641035283234580304928976530633429247073983103755675885370170057877195812227255200365101268493262916
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1561 : ∀ n : ℕ, 1561 ≤ n → n < 1691 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1561 1691
    301263707007658544422328824669239758425732832705263322443296899828438100922560639143477863276491610689379912294503263726228191606098249282502112077244648292462589225321588229393181040580333254838304288547884478380111899774043723407558
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1691 : ∀ n : ℕ, 1691 ≤ n → n < 1821 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1691 1821
    897532235039761082860107188490209429585235988600084612012303708049146315746633711681581516362455326595157419784462608608109244364262510058604908213537541782424590335242915680428085508068714859663811529912197156247665095779273927303256
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private lemma band1821 : ∀ n : ℕ, 1821 ≤ n → n < 1931 →
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) :=
  band 1821 1931
    77361336533829281167556327615096482834760207960142583303993927339728973685110348767509330005421625846169739589475184150556154742158270691934125975505447667383374113217557453695045496666451276038222
    (by decide +kernel)

set_option maxHeartbeats 900000 in
private lemma short_search (n : ℕ) (u : n < 1931) (l : 0 < n) :
    n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧ (x^2+n).Prime := by
  have a : n ∈ ([5,11,26,29,41,59,314,326,341,479,545,569,626,749,755,881,1784] : List ℕ) ∨
      ∃ x < 58, 0 < x ∧ x^2 ≤ 3*n ∧
        ((x^2+n < 89 ∧ (x^2+n).Prime) ∨ Nat.gcd (x^2+n) (Nat.factorial 88) = 1) := by
    by_cases h1 : n < 131
    · exact band1 n (by omega) h1
    by_cases h131 : n < 261
    · exact band131 n (by omega) h131
    by_cases h261 : n < 391
    · exact band261 n (by omega) h261
    by_cases h391 : n < 521
    · exact band391 n (by omega) h391
    by_cases h521 : n < 651
    · exact band521 n (by omega) h521
    by_cases h651 : n < 781
    · exact band651 n (by omega) h651
    by_cases h781 : n < 911
    · exact band781 n (by omega) h781
    by_cases h911 : n < 1041
    · exact band911 n (by omega) h911
    by_cases h1041 : n < 1171
    · exact band1041 n (by omega) h1041
    by_cases h1171 : n < 1301
    · exact band1171 n (by omega) h1171
    by_cases h1301 : n < 1431
    · exact band1301 n (by omega) h1301
    by_cases h1431 : n < 1561
    · exact band1431 n (by omega) h1431
    by_cases h1561 : n < 1691
    · exact band1561 n (by omega) h1561
    by_cases h1691 : n < 1821
    · exact band1691 n (by omega) h1691
    exact band1821 n (by omega) u
  rcases a with h | ⟨x,b,c,d,e⟩
  · exact Or.inl h
  · have : 0 < x^2 := by positivity
    exact Or.inr ⟨x,b,c,d,screened (by omega) (by omega) e⟩

theorem finite_classification (n p : ℕ) (hn : 1 ≤ n) (hn' : n < 1931)
    (hp : IsLeast (S n) p) (hns : ¬ IsSquare (p-n)) : p-n ∈ known := by
  rcases short_search n hn' hn with h | ⟨x,_,hx,hb,hq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [hp.unique min5]
      unfold known
      decide
    · rw [hp.unique min11] at hns
      exact (hns (by decide +kernel)).elim
    · rw [hp.unique min26] at hns
      exact (hns (by decide +kernel)).elim
    · rw [hp.unique min29] at hns
      exact (hns (by decide +kernel)).elim
    · rw [hp.unique min41]
      unfold known
      decide
    · rw [hp.unique min59]
      unfold known
      decide
    · rw [hp.unique min314]
      unfold known
      decide
    · rw [hp.unique min326] at hns
      exact (hns (by decide +kernel)).elim
    · rw [hp.unique min341]
      unfold known
      decide
    · rw [hp.unique min479]
      unfold known
      decide
    · rw [hp.unique min545] at hns
      exact (hns (by decide +kernel)).elim
    · rw [hp.unique min569] at hns
      exact (hns (by decide +kernel)).elim
    · rw [hp.unique min626]
      unfold known
      decide
    · rw [hp.unique min749]
      unfold known
      decide
    · rw [hp.unique min755]
      unfold known
      decide
    · rw [hp.unique min881]
      unfold known
      decide
    · rw [hp.unique min1784]
      unfold known
      decide
  · have := hp.2 (first_row hx hq)
    exact (hns (small_is_square hp (by omega))).elim

theorem all_witnesses {d : ℕ} (hd : d ∈ known) :
    ∃ n p : ℕ, 1 ≤ n ∧ IsLeast (S n) p ∧ d = p - n ∧ ¬ IsSquare d := by
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨5,29,by decide,min5,rfl,by decide +kernel⟩
  · exact ⟨41,173,by decide,min41,rfl,by decide +kernel⟩
  · exact ⟨59,317,by decide,min59,rfl,by decide +kernel⟩
  · exact ⟨341,1373,by decide,min341,rfl,by decide +kernel⟩
  · exact ⟨314,1481,by decide,min314,rfl,by decide +kernel⟩
  · exact ⟨479,1997,by decide,min479,rfl,by decide +kernel⟩
  · exact ⟨626,2729,by decide,min626,rfl,by decide +kernel⟩
  · exact ⟨749,3221,by decide,min749,rfl,by decide +kernel⟩
  · exact ⟨881,3533,by decide,min881,rfl,by decide +kernel⟩
  · exact ⟨755,3461,by decide,min755,rfl,by decide +kernel⟩
  · exact ⟨1784,7577,by decide,min1784,rfl,by decide +kernel⟩

/-- On the tail, a candidate from either of the first two rows is sufficient. -/
private lemma descend (h : H1) {n p : ℕ} (hn : 1931 ≤ n) (hp : IsLeast (S n) p)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ 2)
    (hq : (x^2+n*y^2).Prime) (hle : x^2+n*y^2 ≤ p) : IsSquare (p-n) := by
  have aux (z : ℕ) (hz : 0 < z) (hr : (z^2+n).Prime) (le : z^2+n ≤ p) :
      IsSquare (p-n) := by
    have e := le_antisymm (hp.2 (first_row hz hr)) le
    exact ⟨z,by rw [e,Nat.add_sub_cancel,pow_two]⟩
  interval_cases y
  · simp only [one_pow,mul_one] at hq hle
    exact aux x hx hq hle
  · rw [show n*2^2 = 4*n by ring] at hq hle
    obtain ⟨z,hz,hr,b⟩ := h n x hn hx hq
    exact aux z hz hr (by omega)

theorem tail (h : H1) (g : H2) {n p : ℕ} (hn : 1931 ≤ n) (hp : IsLeast (S n) p) :
    IsSquare (p - n) := by
  obtain ⟨hq,x,y,hx,hy,e⟩ := hp.1
  subst p
  by_cases b : y ≤ 2
  · exact descend h hn hp x y hx hy b hq le_rfl
  · obtain ⟨u,v,hu,hv,hv',hr,hle⟩ := g n x y hn hx (by omega) hq
    exact descend h hn hp u v hu hv hv' hr hle

/-- The comparisons do not strengthen the conjecture. If it holds, choose a least prime
below any given prime, then recover a first-row representation. -/
theorem necessary (h :
    {d : ℕ | ∃ n p : ℕ, 1 ≤ n ∧ IsLeast (S n) p ∧ d = p - n ∧ ¬ IsSquare d} =
      (known : Set ℕ)) : H1 ∧ H2 := by
  have aux (n p : ℕ) (hn : 1931 ≤ n) (hp : p ∈ S n) :
      ∃ z : ℕ, 0 < z ∧ (z^2+n).Prime ∧ z^2+n ≤ p := by
    let q := sInf (S n)
    have hq : IsLeast (S n) q := ⟨Nat.sInf_mem ⟨p,hp⟩, fun _ ha => Nat.sInf_le ha⟩
    obtain ⟨hr,x,y,hx,hy,e⟩ := hq.1
    have pos : n < q := by
      have := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hy 2)
      have : 0 < x^2 := by positivity
      nlinarith
    have sq : IsSquare (q-n) := by
      by_contra hns
      have mem : q-n ∈ (known : Set ℕ) := by
        rw [← h]
        exact ⟨n,q,by omega,hq,rfl,hns⟩
      have le : q-n ≤ 5793 := by
        change q-n ∈ known at mem
        simp only [known,Finset.mem_insert,Finset.mem_singleton] at mem
        omega
      exact hns (small_is_square hq (by omega))
    obtain ⟨z,hz⟩ := sq
    rw [← pow_two] at hz
    have he : z^2+n = q := by omega
    refine ⟨z,?_,he.symm ▸ hr,he.symm ▸ hq.2 hp⟩
    by_contra! h0
    have : z = 0 := by omega
    subst z
    norm_num at he
    omega
  constructor
  · intro n x hn hx hp
    obtain ⟨z,hz,hp',hle⟩ := aux n (x^2+4*n) hn ⟨hp,x,2,hx,by decide,by ring⟩
    exact ⟨z,hz,hp',by omega⟩
  · intro n x y hn hx hy hp
    obtain ⟨z,hz,hp',hle⟩ := aux n (x^2+n*y^2) hn ⟨hp,x,y,hx,by omega,rfl⟩
    exact ⟨z,1,hz,by decide,by decide,by simpa using hp',by simpa using hle⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275115.main := by
  intro h g
  ext d
  constructor
  · rintro ⟨n,p,hn,hp,rfl,hns⟩
    by_cases b : n < 1931
    · exact finite_classification n p hn b hp hns
    · exact (hns (tail h g (by omega) hp)).elim
  · exact all_witnesses

end OMA.R_oeis_a275115_R2
