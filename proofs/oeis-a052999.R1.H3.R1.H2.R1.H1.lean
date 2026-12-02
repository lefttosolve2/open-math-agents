import OMAReductions.R_oeis_a052999_R1_H3_R1_H2_R1

/-!
Every prime with exactly six or seven nonzero decimal digits has a different
prime with the same multiset of nonzero digits. The verified table supplies
two different primes for each of 1866 six-digit and 4064 seven-digit
multisets. The input prime may contain arbitrarily many zero digits.

Each packed record stores the sorted digit key followed by two base-10^9
fields holding the prime witnesses. Lean checks every key and both primes.
Trial certificates check coprimality with a verified small-prime product. Larger
witnesses are certified by Lucas's criterion.

Conjecture: Sean A. Irvine, OEIS A052999 (2021).
Formal statement: @cjchaffin. Original digit-count reduction: @hafidh561.
-/


namespace A052999Seven

open OMA.S_oeis_a052999 (nonzeroDigits sameNonzeroDigits)

private def modPow (a m n : ℕ) : ℕ :=
  Nat.binaryRec (1 % m)
    (fun b _ r => if b then (a*r*r)%m else (r*r)%m) n

private theorem cast_modPow (a m n : ℕ) :
    (modPow a m n : ZMod m) = (a : ZMod m)^n := by
  induction n using Nat.binaryRec' with
  | zero => simp [modPow, ZMod.natCast_mod]
  | bit b k h ih =>
    unfold modPow
    rw [Nat.binaryRec_eq b k (Or.inr h)]
    change ((if b then (a * modPow a m k * modPow a m k) % m
      else (modPow a m k * modPow a m k) % m : ℕ) : ZMod m) = _
    cases b <;> simp [Nat.bit, ZMod.natCast_mod, ih, pow_add, pow_mul] <;> ring

private theorem modPow_lt (a m n : ℕ) (hm : 0 < m) : modPow a m n < m := by
  induction n using Nat.binaryRec' with
  | zero => exact Nat.mod_lt _ hm
  | bit b k h ih =>
    unfold modPow
    rw [Nat.binaryRec_eq b k (Or.inr h)]
    split <;> exact Nat.mod_lt _ hm

private theorem lucasWithFactors (p a : ℕ) (factors : List ℕ)
    (hp : 1 < p) (hprod : factors.prod = p-1)
    (hpow : modPow a p (p-1) = 1)
    (hf : ∀ r ∈ factors, r.Prime ∧ modPow a p ((p-1)/r) ≠ 1) : p.Prime := by
  have hpos : 0 < p := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_modPow, hpow, Nat.cast_one]
  · intro q hq hd hbad
    have hmem : q ∈ factors := by
      have hdiv : q ∣ factors.prod := by simpa [hprod] using hd
      have all_prime (r : ℕ) (hr : r ∈ factors) := (hf r hr).1
      clear hprod hpow hf hd hbad
      induction factors with
      | nil => exact (hq.ne_one (Nat.dvd_one.mp hdiv)).elim
      | cons r t ih =>
        rw [List.prod_cons, hq.dvd_mul] at hdiv
        rcases hdiv with h | h
        · have he := ((all_prime r (by simp)).dvd_iff_eq hq.ne_one).mp h
          simp [he]
        · exact List.mem_cons_of_mem _ (ih h (fun x hx => all_prime x (List.mem_cons_of_mem _ hx)))
    apply (hf q hmem).2
    rw [← cast_modPow] at hbad
    have hbad' : (modPow a p ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      hbad.trans Nat.cast_one.symm
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hbad'
    rwa [Nat.mod_eq_of_lt (modPow_lt _ _ _ hpos), Nat.mod_eq_of_lt hp] at h


private def wheelOk (B wheel : ℕ) : Bool :=
  (List.range (B+1)).all (fun q => decide (q ≤ 1) || Nat.gcd q wheel != 1)

private structure TrialBound where
  size : ℕ
  wheel : ℕ
  ok : wheelOk size wheel = true

private theorem TrialBound.dvd_wheel (B : TrialBound) {q : ℕ} (hp : q.Prime)
    (hq : q ≤ B.size) : q ∣ B.wheel := by
  have h := List.all_eq_true.mp B.ok q (List.mem_range.mpr (Nat.lt_succ_of_le hq))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  have h' := h.resolve_left (Nat.not_le_of_lt hp.one_lt)
  by_contra hn
  exact h' (hp.coprime_iff_not_dvd.mpr hn)


private def storedWheel4 : ℕ := 6

set_option maxRecDepth 32768 in
private theorem wheel4_ok : wheelOk 4 storedWheel4 = true := rfl

private def bound4 : TrialBound := ⟨4, storedWheel4, wheel4_ok⟩

private def storedWheel8 : ℕ := 210

set_option maxRecDepth 32768 in
private theorem wheel8_ok : wheelOk 8 storedWheel8 = true := rfl

private def bound8 : TrialBound := ⟨8, storedWheel8, wheel8_ok⟩

private def storedWheel16 : ℕ := 30030

set_option maxRecDepth 32768 in
private theorem wheel16_ok : wheelOk 16 storedWheel16 = true := rfl

private def bound16 : TrialBound := ⟨16, storedWheel16, wheel16_ok⟩

private def storedWheel32 : ℕ := 200560490130

set_option maxRecDepth 32768 in
private theorem wheel32_ok : wheelOk 32 storedWheel32 = true := rfl

private def bound32 : TrialBound := ⟨32, storedWheel32, wheel32_ok⟩

private def storedWheel64 : ℕ := 117288381359406970983270

set_option maxRecDepth 32768 in
private theorem wheel64_ok : wheelOk 64 storedWheel64 = true := rfl

private def bound64 : TrialBound := ⟨64, storedWheel64, wheel64_ok⟩

private def storedWheel128 : ℕ := 4014476939333036189094441199026045136645885247730

set_option maxRecDepth 32768 in
private theorem wheel128_ok : wheelOk 128 storedWheel128 = true := rfl

private def bound128 : TrialBound := ⟨128, storedWheel128, wheel128_ok⟩

private def storedWheel256 : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

set_option maxRecDepth 32768 in
private theorem wheel256_ok : wheelOk 256 storedWheel256 = true := rfl

private def bound256 : TrialBound := ⟨256, storedWheel256, wheel256_ok⟩

private def storedWheel512 : ℕ := 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030

set_option maxRecDepth 32768 in
private theorem wheel512_ok : wheelOk 512 storedWheel512 = true := rfl

private def bound512 : TrialBound := ⟨512, storedWheel512, wheel512_ok⟩

private def storedWheel1024 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530

set_option maxRecDepth 32768 in
private theorem wheel1024_ok : wheelOk 1024 storedWheel1024 = true := rfl

private def bound1024 : TrialBound := ⟨1024, storedWheel1024, wheel1024_ok⟩

private def storedWheel2048 : ℕ := 19715709508360953114374661372140832573527668916105872794926333060297871449651734582409991668843441820266278378118728485148168052527337670919674223469012969178672977227072795398306263493830356381829963553984977106476223553289236874490965490814683907479774989742598973059492724655933525009014366770606113797909787756429946279379148422779873023509692425578789431844457340362331184484513003069790241825471100067435615791316203952602424495432459080705440658240652502007397553198195118594362221080000427604407098288753451636312836956904634164235592657407712347190431248214702715894315629036857892557110457128346323257946583100638693178044822811318079790804932655795200315297303921003642387711141261860563345607520337980150595956420269786329953669494070024182468864254588770792312987994835613679486548183532710482875782243678422568782859055176331229157823021755575280190

set_option maxRecDepth 32768 in
private theorem wheel2048_ok : wheelOk 2048 storedWheel2048 = true := rfl

private def bound2048 : TrialBound := ⟨2048, storedWheel2048, wheel2048_ok⟩

private def storedWheel4096 : ℕ := 1203914594293071947027859878588534472710996843355561850008714936932493122716058548993681173695214007103209640253414271055512275013812954973284983748123889548756867132787002962025393760304108479036240027207974200954446015030713121721243894717674810318073260170091267295656918827216831511361604639538713700822981636245151463207541784909327485329149774091398436645530969812113940049385388758729878655956582822688730136895519226934682254377010799453120336612037247767859331311284957451163389106480393405712715976385749209909249159316540861734793182311253035165594833153385348300441152504290832724153505048124175621107035375435262770194816302091434597711666798897674364261583030107119033138212110956062888666113566783294152431824045531848558046621648807342973220362317375323219496422314824084846622503125154821026247955026662525482755381826272358269469160145068062455724356876533304403463637906391633612222610863145441779899494959630077492123499253599733489847429144788640200992682192404085835653560292502805178604325584812465701837943420761452535692233224879813968943516869212625984782664303785176111487814414757602918732692756244537976752509560706440586112581760113922696175340682657545311951868927766672143299915528080417165822902526811292288168986895072939171876177359720739881760245963313420929915871477959173502859145145471669357495827273283672758028500165371848642604827171256762148357097918430088955731073776960447076634186306738209760103349302030423090436147097180660135306558298332952255202815029248435980640982412467393370803158427382465041038794618973312066730307466724656856504254334276221965307101039125575493234571983245748615492409025401499971934486222185720070988132252215199568024119074497556388084447761509381108623156788854266062940790

set_option maxRecDepth 32768 in
private theorem wheel4096_ok : wheelOk 4096 storedWheel4096 = true := rfl

private def bound4096 : TrialBound := ⟨4096, storedWheel4096, wheel4096_ok⟩

private def trialBound (p : ℕ) : TrialBound :=

  if p ≤ 16 then bound4 else

  if p ≤ 64 then bound8 else

  if p ≤ 256 then bound16 else

  if p ≤ 1024 then bound32 else

  if p ≤ 4096 then bound64 else

  if p ≤ 16384 then bound128 else

  if p ≤ 65536 then bound256 else

  if p ≤ 262144 then bound512 else

  if p ≤ 1048576 then bound1024 else

  if p ≤ 4194304 then bound2048 else

  bound4096
private def fastPrime (p : ℕ) : Prop :=
  p = 2 ∨ p = 3 ∨
  let t := trialBound p
  2 ≤ p ∧ p ≤ t.size^2 ∧ Nat.gcd p t.wheel = 1

private instance (p : ℕ) : Decidable (fastPrime p) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _ ∧ _)))

private theorem fastPrime_sound {p : ℕ} : fastPrime p → p.Prime := by
  rintro (rfl | rfl | ⟨hp, hB, hg⟩)
  · exact Nat.prime_two
  · exact Nat.prime_three
  · by_contra hn
    have hm : (p.minFac)^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
    have hle : p.minFac ≤ (trialBound p).size := by
      by_contra! hlt
      have hpow := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    have hprime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) ((trialBound p).dvd_wheel hprime hle)
    rw [hg] at hd
    exact hprime.ne_one (Nat.dvd_one.mp hd)

private structure LucasRecord where
  p : ℕ
  a : ℕ
  factors : List ℕ

private def certValid (known : List ℕ) (cert : LucasRecord) : Bool :=
  let ⟨p,a,fs⟩ := cert
  decide (1 < p) && (fs.prod == p-1) && (modPow a p (p-1) == 1) &&
  fs.all (fun q => (decide (fastPrime q) || known.contains q) &&
    modPow a p ((p-1)/q) != 1)

private theorem certValid_sound {known : List ℕ} (hl : ∀ q ∈ known, q.Prime)
    {cert : LucasRecord} (hc : certValid known cert = true) : cert.p.Prime := by
  obtain ⟨p,a,fs⟩ := cert
  simp only [certValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hp,hprod⟩,hpw⟩,hf⟩ := hc
  apply lucasWithFactors p a fs hp hprod hpw
  intro q hq
  have hv := List.all_eq_true.mp hf q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    bne_iff_ne] at hv
  exact ⟨hv.1.elim fastPrime_sound (hl q), hv.2⟩

private def certsValid : List ℕ → List LucasRecord → Bool
  | _, [] => true
  | known, cert :: cs => certValid known cert && certsValid (cert.p :: known) cs

private theorem certsValid_sound {known : List ℕ} (hl : ∀ q ∈ known, q.Prime)
    {certs : List LucasRecord} (hc : certsValid known certs = true) :
    ∀ q ∈ certs.map LucasRecord.p, q.Prime := by
  induction certs generalizing known with
  | nil => simp
  | cons cert cs ih =>
    have h : certValid known cert = true ∧ certsValid (cert.p :: known) cs = true := by
      simpa only [certsValid, Bool.and_eq_true] using hc
    obtain ⟨hc₁,hc₂⟩ := h
    have hp := certValid_sound hl hc₁
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hp
    · apply ih (known := cert.p :: known) _ hc₂ q hq
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hp
      · exact hl x hx



private def known0 : List ℕ := []

private theorem known0_ok : ∀ q ∈ known0, Nat.Prime q := by simp [known0]

private def lucas0 : List LucasRecord := [
  ⟨10842593, 3, [2, 2, 2, 2, 2, 79, 4289]⟩,
  ⟨11010113, 3, [2, 2, 2, 2, 2, 2, 71, 2423]⟩,
  ⟨11110111, 3, [2, 3, 5, 11, 131, 257]⟩,
  ⟨11111101, 2, [2, 2, 3, 5, 5, 7, 11, 13, 37]⟩,
  ⟨11201111, 22, [2, 5, 691, 1621]⟩]
private theorem lucas0_ok : certsValid known0 lucas0 = true := rfl
private def known1 : List ℕ := lucas0.map LucasRecord.p ++ known0
private theorem known1_ok : ∀ q ∈ known1, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known0_ok lucas0_ok q h
  · exact known0_ok q h

private def lucas1 : List LucasRecord := [
  ⟨14801471, 22, [2, 5, 251, 5897]⟩,
  ⟨15101111, 7, [2, 5, 23, 65657]⟩,
  ⟨16581833, 3, [2, 2, 2, 19, 43, 43, 59]⟩,
  ⟨20022229, 2, [2, 2, 3, 3, 3, 3, 3, 20599]⟩,
  ⟨20202227, 2, [2, 11, 918283]⟩]
private theorem lucas1_ok : certsValid known1 lucas1 = true := rfl
private def known2 : List ℕ := lucas1.map LucasRecord.p ++ known1
private theorem known2_ok : ∀ q ∈ known2, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known1_ok lucas1_ok q h
  · exact known1_ok q h

private def lucas2 : List LucasRecord := [
  ⟨20202229, 2, [2, 2, 3, 3, 561173]⟩,
  ⟨20222021, 3, [2, 2, 5, 7, 13, 41, 271]⟩,
  ⟨20222227, 3, [2, 3, 3, 461, 2437]⟩,
  ⟨22020227, 2, [2, 11010113]⟩,
  ⟨22022227, 2, [2, 3, 3, 3, 47, 8677]⟩]
private theorem lucas2_ok : certsValid known2 lucas2 = true := rfl
private def known3 : List ℕ := lucas2.map LucasRecord.p ++ known2
private theorem known3_ok : ∀ q ∈ known3, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known2_ok lucas2_ok q h
  · exact known2_ok q h

private def lucas3 : List LucasRecord := [
  ⟨22202021, 3, [2, 2, 5, 557, 1993]⟩,
  ⟨22749997, 2, [2, 2, 3, 1895833]⟩,
  ⟨30222223, 3, [2, 3, 47, 107171]⟩,
  ⟨38303333, 2, [2, 2, 827, 11579]⟩,
  ⟨40444447, 3, [2, 3, 7, 962963]⟩]
private theorem lucas3_ok : certsValid known3 lucas3 = true := rfl
private def known4 : List ℕ := lucas3.map LucasRecord.p ++ known3
private theorem known4_ok : ∀ q ∈ known4, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known3_ok lucas3_ok q h
  · exact known3_ok q h

private def lucas4 : List LucasRecord := [
  ⟨41111101, 2, [2, 2, 3, 3, 5, 5, 17, 2687]⟩,
  ⟨44044423, 5, [2, 3, 283, 25939]⟩,
  ⟨44400443, 2, [2, 23, 965227]⟩,
  ⟨44404447, 3, [2, 3, 7400741]⟩,
  ⟨44420449, 11, [2, 2, 2, 2, 2, 3, 462713]⟩]
private theorem lucas4_ok : certsValid known4 lucas4 = true := rfl
private def known5 : List ℕ := lucas4.map LucasRecord.p ++ known4
private theorem known5_ok : ∀ q ∈ known5, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known4_ok lucas4_ok q h
  · exact known4_ok q h

private def lucas5 : List LucasRecord := [
  ⟨44444209, 7, [2, 2, 2, 2, 3, 925921]⟩,
  ⟨44644409, 3, [2, 2, 2, 41, 136111]⟩,
  ⟨48044441, 3, [2, 2, 2, 5, 1201111]⟩,
  ⟨48404441, 3, [2, 2, 2, 5, 7, 17, 10169]⟩,
  ⟨50333333, 3, [2, 2, 7, 241, 7459]⟩]
private theorem lucas5_ok : certsValid known5 lucas5 = true := rfl
private def known6 : List ℕ := lucas5.map LucasRecord.p ++ known5
private theorem known6_ok : ∀ q ∈ known6, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known5_ok lucas5_ok q h
  · exact known5_ok q h

private def lucas6 : List LucasRecord := [
  ⟨50444441, 3, [2, 2, 2, 5, 17, 31, 2393]⟩,
  ⟨50555441, 6, [2, 2, 2, 2, 5, 13, 48611]⟩,
  ⟨50555521, 17, [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 67, 131]⟩,
  ⟨50555543, 5, [2, 19, 37, 41, 877]⟩,
  ⟨54444041, 3, [2, 2, 2, 5, 7, 194443]⟩]
private theorem lucas6_ok : certsValid known6 lucas6 = true := rfl
private def known7 : List ℕ := lucas6.map LucasRecord.p ++ known6
private theorem known7_ok : ∀ q ∈ known7, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known6_ok lucas6_ok q h
  · exact known6_ok q h

private def lucas7 : List LucasRecord := [
  ⟨55005553, 5, [2, 2, 2, 2, 3, 3, 7, 197, 277]⟩,
  ⟨55505353, 5, [2, 2, 2, 3, 7, 330389]⟩,
  ⟨55505557, 5, [2, 2, 3, 3, 1541821]⟩,
  ⟨55550459, 2, [2, 17, 1633837]⟩,
  ⟨55550527, 6, [2, 3, 17, 544613]⟩]
private theorem lucas7_ok : certsValid known7 lucas7 = true := rfl
private def known8 : List ℕ := lucas7.map LucasRecord.p ++ known7
private theorem known8_ok : ∀ q ∈ known8, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known7_ok lucas7_ok q h
  · exact known7_ok q h

private def lucas8 : List LucasRecord := [
  ⟨55550557, 5, [2, 2, 3, 3, 3, 514357]⟩,
  ⟨55555033, 10, [2, 2, 2, 3, 13, 13, 13697]⟩,
  ⟨56505551, 7, [2, 5, 5, 263, 4297]⟩,
  ⟨60066667, 3, [2, 3, 3, 11, 303367]⟩,
  ⟨60555553, 5, [2, 2, 2, 2, 2, 3, 47, 13421]⟩]
private theorem lucas8_ok : certsValid known8 lucas8 = true := rfl
private def known9 : List ℕ := lucas8.map LucasRecord.p ++ known8
private theorem known9_ok : ∀ q ∈ known9, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known8_ok lucas8_ok q h
  · exact known8_ok q h

private def lucas9 : List LucasRecord := [
  ⟨60666611, 6, [2, 5, 6066661]⟩,
  ⟨60666623, 5, [2, 823, 36857]⟩,
  ⟨60666667, 3, [2, 3, 29, 151, 2309]⟩,
  ⟨60866669, 2, [2, 2, 853, 17839]⟩,
  ⟨62202227, 2, [2, 199, 373, 419]⟩]
private theorem lucas9_ok : certsValid known9 lucas9 = true := rfl
private def known10 : List ℕ := lucas9.map LucasRecord.p ++ known9
private theorem known10_ok : ∀ q ∈ known10, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known9_ok lucas9_ok q h
  · exact known9_ok q h

private def lucas10 : List LucasRecord := [
  ⟨65055559, 6, [2, 3, 10842593]⟩,
  ⟨66066661, 7, [2, 2, 3, 3, 5, 11, 61, 547]⟩,
  ⟨66606667, 2, [2, 3, 7, 19, 19, 23, 191]⟩,
  ⟨66662069, 2, [2, 2, 11, 29, 89, 587]⟩,
  ⟨66666049, 11, [2, 2, 2, 2, 2, 2, 3, 331, 1049]⟩]
private theorem lucas10_ok : certsValid known10 lucas10 = true := rfl
private def known11 : List ℕ := lucas10.map LucasRecord.p ++ known10
private theorem known11_ok : ∀ q ∈ known11, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known10_ok lucas10_ok q h
  · exact known10_ok q h

private def lucas11 : List LucasRecord := [
  ⟨66666059, 2, [2, 31, 1075259]⟩,
  ⟨70666663, 3, [2, 3, 11, 11, 19, 47, 109]⟩,
  ⟨74444047, 3, [2, 3, 401, 30941]⟩,
  ⟨77077177, 13, [2, 2, 2, 3, 11, 281, 1039]⟩,
  ⟨77707757, 2, [2, 2, 7, 2775277]⟩]
private theorem lucas11_ok : certsValid known11 lucas11 = true := rfl
private def known12 : List ℕ := lucas11.map LucasRecord.p ++ known11
private theorem known12_ok : ∀ q ∈ known12, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known11_ok lucas11_ok q h
  · exact known11_ok q h

private def lucas12 : List LucasRecord := [
  ⟨77777107, 5, [2, 3, 11, 11, 149, 719]⟩,
  ⟨80111111, 11, [2, 5, 173, 46307]⟩,
  ⟨80444449, 11, [2, 2, 2, 2, 2, 3, 3, 3, 7, 47, 283]⟩,
  ⟨80555551, 3, [2, 3, 5, 5, 537037]⟩,
  ⟨80808887, 5, [2, 47, 859669]⟩]
private theorem lucas12_ok : certsValid known12 lucas12 = true := rfl
private def known13 : List ℕ := lucas12.map LucasRecord.p ++ known12
private theorem known13_ok : ∀ q ∈ known13, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known12_ok lucas12_ok q h
  · exact known12_ok q h

private def lucas13 : List LucasRecord := [
  ⟨80880889, 7, [2, 2, 2, 3, 11, 306367]⟩,
  ⟨80888881, 7, [2, 2, 2, 2, 3, 5, 47, 71, 101]⟩,
  ⟨82220227, 2, [2, 3, 11, 11, 109, 1039]⟩,
  ⟨88066669, 2, [2, 2, 3, 7338889]⟩,
  ⟨88088681, 3, [2, 2, 2, 5, 691, 3187]⟩]
private theorem lucas13_ok : certsValid known13 lucas13 = true := rfl
private def known14 : List ℕ := lucas13.map LucasRecord.p ++ known13
private theorem known14_ok : ∀ q ∈ known14, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known13_ok lucas13_ok q h
  · exact known13_ok q h

private def lucas14 : List LucasRecord := [
  ⟨88088683, 5, [2, 3, 11, 43, 31039]⟩,
  ⟨88608889, 7, [2, 2, 2, 3, 3, 821, 1499]⟩,
  ⟨88808483, 2, [2, 7, 7, 79, 11471]⟩,
  ⟨88808827, 2, [2, 3, 14801471]⟩,
  ⟨88808857, 10, [2, 2, 2, 3, 3700369]⟩]
private theorem lucas14_ok : certsValid known14 lucas14 = true := rfl
private def known15 : List ℕ := lucas14.map LucasRecord.p ++ known14
private theorem known15_ok : ∀ q ∈ known15, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known14_ok lucas14_ok q h
  · exact known14_ok q h

private def lucas15 : List LucasRecord := [
  ⟨88880221, 6, [2, 2, 3, 3, 3, 5, 11, 13, 1151]⟩,
  ⟨88880867, 2, [2, 41, 1083913]⟩,
  ⟨88880881, 13, [2, 2, 2, 2, 3, 5, 11, 131, 257]⟩,
  ⟨88884083, 5, [2, 7, 6348863]⟩,
  ⟨90222227, 2, [2, 6427, 7019]⟩]
private theorem lucas15_ok : certsValid known15 lucas15 = true := rfl
private def known16 : List ℕ := lucas15.map LucasRecord.p ++ known15
private theorem known16_ok : ∀ q ∈ known16, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known15_ok lucas15_ok q h
  · exact known15_ok q h

private def lucas16 : List LucasRecord := [
  ⟨90888881, 3, [2, 2, 2, 2, 5, 1136111]⟩,
  ⟨90999959, 7, [2, 7, 7, 7, 109, 1217]⟩,
  ⟨90999989, 2, [2, 2, 22749997]⟩,
  ⟨95055559, 3, [2, 3, 13, 239, 5099]⟩,
  ⟨95555507, 2, [2, 499, 95747]⟩]
private theorem lucas16_ok : certsValid known16 lucas16 = true := rfl
private def known17 : List ℕ := lucas16.map LucasRecord.p ++ known16
private theorem known17_ok : ∀ q ∈ known17, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known16_ok lucas16_ok q h
  · exact known16_ok q h

private def lucas17 : List LucasRecord := [
  ⟨99490999, 3, [2, 3, 16581833]⟩,
  ⟨99909991, 3, [2, 3, 3, 3, 5, 37, 73, 137]⟩,
  ⟨99990799, 15, [2, 3, 23, 37, 19583]⟩,
  ⟨99999079, 3, [2, 3, 23, 724631]⟩,
  ⟨99999509, 3, [2, 2, 7, 17, 19, 11057]⟩]
private theorem lucas17_ok : certsValid known17 lucas17 = true := rfl
private def known18 : List ℕ := lucas17.map LucasRecord.p ++ known17
private theorem known18_ok : ∀ q ∈ known18, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known17_ok lucas17_ok q h
  · exact known17_ok q h

private def lucas18 : List LucasRecord := [
  ⟨200222221, 2, [2, 2, 3, 5, 11, 303367]⟩,
  ⟨202022221, 14, [2, 2, 3, 5, 17, 37, 53, 101]⟩,
  ⟨404444041, 59, [2, 2, 2, 3, 5, 7, 7, 11, 13, 13, 37]⟩,
  ⟨404444401, 19, [2, 2, 2, 2, 3, 5, 5, 47, 71, 101]⟩,
  ⟨550550551, 6, [2, 3, 5, 5, 11, 333667]⟩]
private theorem lucas18_ok : certsValid known18 lucas18 = true := rfl
private def known19 : List ℕ := lucas18.map LucasRecord.p ++ known18
private theorem known19_ok : ∀ q ∈ known19, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known18_ok lucas18_ok q h
  · exact known18_ok q h

private def lucas19 : List LucasRecord := [
  ⟨550555051, 2, [2, 3, 5, 5, 73, 137, 367]⟩,
  ⟨606066661, 2, [2, 2, 3, 3, 5, 17, 37, 53, 101]⟩,
  ⟨808088887, 5, [2, 3, 3, 3, 3, 11, 19, 29, 823]⟩,
  ⟨880888087, 3, [2, 3, 3, 13, 23, 163673]⟩]
private theorem lucas19_ok : certsValid known19 lucas19 = true := rfl
private def known20 : List ℕ := lucas19.map LucasRecord.p ++ known19
private theorem known20_ok : ∀ q ∈ known20, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact certsValid_sound known19_ok lucas19_ok q h
  · exact known19_ok q h

private def certifiedPrime (p : ℕ) : Prop :=
  fastPrime p ∨ p ∈ known20

private instance (p : ℕ) : Decidable (certifiedPrime p) := inferInstanceAs (Decidable (_ ∨ _))

private theorem certifiedPrime_sound {p : ℕ} (hp : certifiedPrime p) : p.Prime :=
  hp.elim fastPrime_sound (known20_ok p)


private def sorted (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

private def unitDigit (a : ℕ) : Bool := a == 1 || a == 3 || a == 7 || a == 9

private def allowed (l : List ℕ) : Bool :=
  (l.sum % 3 != 0) && l.any unitDigit && !(l.all (· == 7))

private def witnessBase : ℕ := 1000000000

private def rowKey (row : ℕ) : ℕ := row / witnessBase / witnessBase
private def firstPrime (row : ℕ) : ℕ := row / witnessBase % witnessBase
private def secondPrime (row : ℕ) : ℕ := row % witnessBase

private def validRow (row : ℕ) : Bool :=
  let p := firstPrime row
  let q := secondPrime row
  let l := Nat.digits 10 (rowKey row)
  decide (certifiedPrime p ∧ certifiedPrime q ∧ p ≠ q ∧
    sorted (nonzeroDigits p) = l ∧ sorted (nonzeroDigits q) = l)

private structure CheckedBlock where
  rows : List ℕ
  ok : rows.all validRow = true

private def emptyBlock : CheckedBlock := ⟨[], rfl⟩



private def b111_0 : List ℕ := [
  211111000111121000111211, 311111000113111000131111, 511111000511111001101511, 611111000111611000611111,
  811111001101811001110181, 911111000111119000111191, 221111000112121001011221, 421111000141121000142111,
  521111000111521000115211, 721111000111127000111217, 821111000111821000112181, 331111000113131000131113]

private theorem b111_0_ok : b111_0.all validRow = true := rfl

private def b111_1 : List ℕ := [
  431111000111143000111341, 631111000113161000116113, 731111000111317000111731, 931111000111913000119131,
  541111000141511000151141, 641111000111641000114161, 841111000118411000141181, 941111000111149000111491,
  551111000115151000511151, 751111000111751000115117, 851111000111581000115811, 661111000161611000616111]

private theorem b111_1_ok : b111_1.all validRow = true := rfl

private def b111_2 : List ℕ := [
  761111000171161001011167, 961111000116191000116911, 871111000111187000111781, 971111000111791000117119,
  881111001018811001108181, 991111000111919000119191, 322111000112213000121123, 422111000112241000114221,
  622111000112261000112621, 722111000111227000121271, 922111000111229000112129, 332111000111323000112331]

private theorem b111_2_ok : b111_2.all validRow = true := rfl

private def b111_3 : List ℕ := [
  532111000111253000112153, 632111000111263000111623, 832111000112831000118213, 932111000112139000112913,
  442111000121441000141241, 542111000115421000125141, 742111000111427000112741, 842111000112481000114281,
  652111000126151000161521, 752111000112571000115127, 952111000112951000121591, 662111000121661000126611]

private theorem b111_3_ok : b111_3.all validRow = true := rfl

private def b111_4 : List ℕ := [
  862111000118621000161281, 962111000111269000112691, 772111000112771000117127, 872111000111827000117281,
  982111000111829000118219, 992111000112199000112919, 433111000113143000113341, 533111000111533000113153,
  733111000111337000111373, 833111000111833000113381, 443111000111443000114143, 643111000114613000116341]

private theorem b111_4_ok : b111_4.all validRow = true := rfl

private def b111_5 : List ℕ := [
  743111000111347000113147, 943111000111439000111493, 553111000115153000115513, 653111000111653000115163,
  853111000115183000115831, 953111000111539000111593, 763111000111637000113167, 863111000111863000116381,
  773111000111773000113177, 973111000111973000113719, 883111000118831000138181, 983111000111893000113189]

private theorem b111_5_ok : b111_5.all validRow = true := rfl

private def b111_6 : List ℕ := [
  544111000114451000144511, 644111000114641000141461, 844111000141481000148411, 944111000114419000114941,
  554111000141551000145511, 754111000114157000114571, 854111000141851000148151, 664111000114661000116461,
  764111000111467000114167, 964111000114691000116491, 874111000111487000111847, 974111000111497000114197]

private theorem b111_6_ok : b111_6.all validRow = true := rfl

private def b111_7 : List ℕ := [
  884111000184181000418181, 994111000111949000114199, 655111000115561000151561, 755111000115571000115751,
  955111000119551000155119, 665111000161561000165161, 865111000115861000151681, 965111000111659000116159,
  775111000111577000115771, 875111000111857000115781, 985111000115891000115981, 995111000111599000111959]

private theorem b111_7_ok : b111_7.all validRow = true := rfl

private def b111_8 : List ℕ := [
  766111000111667000116167, 866111000116681000118661, 776111000111767000116177, 976111000111697000116719,
  886111000116881000118681, 986111000111869000116189, 877111000118717000177811, 977111000111779000111977,
  887111000117881000171881, 997111000111799000111997, 988111000118189000118819, 998111000119891000119981]

private theorem b111_8_ok : b111_8.all validRow = true := rfl

private def b111_9 : List ℕ := [
  1111111011110111011111101, 2111111001111211011201111, 4111111001114111041111101, 5111111001111151015101111,
  7111111001111711001117111, 8111111001111181080111111, 3211111001111213001112113, 4211111001112141001211141,
  6211111001112611001612111, 7211111001112171001127111, 9211111001111219001111921, 3311111001131113001131131]

private theorem b111_9_ok : b111_9.all validRow = true := rfl

private def b111_10 : List ℕ := [
  5311111001111351001111531, 6311111001111361001136111, 8311111001111183001113181, 9311111001131191001191131,
  4411111001411141001411411, 5411111001151141005114111, 7411111001111741001114117, 8411111001111841001114811,
  6511111001111651001151611, 7511111001111157001115117, 9511111001115911001151911, 6611111001111661001611161]

private theorem b111_10_ok : b111_10.all validRow = true := rfl

private def b111_11 : List ℕ := [
  8611111001181611001186111, 9611111001111169001116911, 7711111001111771001117117, 8711111001117811001171811,
  9811111001111189001118911, 9911111001111991001191119, 2221111001121221001212121, 3221111001113221001121231,
  5221111001125121001151221, 6221111001121261001121621, 8221111001112821001122181, 9221111001112129001112291]

private theorem b111_11_ok : b111_11.all validRow = true := rfl

private def b111_12 : List ℕ := [
  4321111001111423001112143, 5321111001112351001112513, 7321111001111723001112731, 8321111001111283001112381,
  4421111001114241001124141, 6421111001114261001142161, 7421111001111247001111427, 9421111001112941001119241,
  5521111001125151001151251, 6521111001112561001112651, 8521111001112581001125811, 9521111001111259001112159]

private theorem b111_12_ok : b111_12.all validRow = true := rfl

private def b111_13 : List ℕ := [
  7621111001121671001126711, 8621111001116281001116821, 7721111001111727001171721, 9721111001112197001112971,
  8821111001128181001128811, 9821111001111289001118219, 3331111001111333001131133, 4331111001111433001131341,
  6331111001116133001161313, 7331111001113137001113173, 9331111001111339001111393, 5431111001111543001113451]

private theorem b111_13_ok : b111_13.all validRow = true := rfl

private def b111_14 : List ℕ := [
  6431111001113461001114361, 8431111001113481001114381, 9431111001111493001113149, 5531111001111553001115351,
  7531111001111573001113157, 8531111001111853001115381, 6631111001116163001116631, 7631111001111637001111673,
  9631111001111639001111963, 8731111001113187001113781, 9731111001111379001111793, 8831111001131881001181183]

private theorem b111_14_ok : b111_14.all validRow = true := rfl

private def b111_15 : List ℕ := [
  9931111001111399001113199, 4441111001144141001441411, 5441111001114541001141541, 7441111001111447001114471,
  8441111001118441001184411, 6541111001114651001115641, 7541111001111457001111547, 9541111001114159001114591,
  6641111001114661001116461, 8641111001114681001161481, 9641111001116419001116491, 7741111001117471001117741]

private theorem b111_15_ok : b111_15.all validRow = true := rfl

private def b111_16 : List ℕ := [
  8741111001117481001118147, 9841111001111489001114891, 9941111001111499001111949, 5551111001115551001155151,
  6551111001115561001151651, 8551111001115581001151581, 9551111001111559001115519, 7651111001116571001116751,
  8651111001116851001151861, 7751111001111577001111757, 9751111001117591001151179, 8851111001118851001151881]

private theorem b111_16_ok : b111_16.all validRow = true := rfl

private def b111_17 : List ℕ := [
  9851111001115189001118519, 6661111001616161001616611, 7661111001111667001117661, 9661111001161169001161619,
  8761111001111687001111867, 9761111001111967001117169, 8861111001118861001181681, 9961111001119169001119691,
  7771111001117177001171771, 8771111001111787001117817, 9871111001111897001117819, 9971111001117199001119179]

private theorem b111_17_ok : b111_17.all validRow = true := rfl

private def b111_18 : List ℕ := [
  8881111001181881001881181, 9881111001118189001181981, 9991111001191199001191991, 2222111001212221001221221,
  4222111001122241001212241, 5222111001125221001212251, 7222111001122721001127221, 8222111001122281001218221,
  3322111001112323001122133, 4322111001121423001122431, 6322111001112623001116223, 7322111001112273001112723]

private theorem b111_18_ok : b111_18.all validRow = true := rfl

private def b111_19 : List ℕ := [
  9322111001112239001121293, 5422111001124251001152421, 6422111001126421001146221, 8422111001122481001122841,
  9422111001121249001122419, 5522111001122551001212551, 7522111001115227001121257, 8522111001128251001128521,
  6622111001162261001162621, 7622111001122761001161227, 9622111001112269001116229, 8722111001112827001127281]

private theorem b111_19_ok : b111_19.all validRow = true := rfl

private def b111_20 : List ℕ := [
  9722111001112729001119227, 8822111001128821001182281, 9922111001212199001212919, 3332111001112333001121333,
  5332111001113253001123351, 6332111001123361001123631, 8332111001112383001112833, 9332111001112339001113239,
  4432111001114423001121443, 5432111001112543001114523, 7432111001114273001114723, 8432111001112483001114283]

private theorem b111_20_ok : b111_20.all validRow = true := rfl

private def b111_21 : List ℕ := [
  6532111001112653001116523, 7532111001113257001113527, 9532111001112359001112953, 6632111001112663001126361,
  8632111001126381001126831, 9632111001112369001116329, 7732111001112737001117273, 8732111001118723001121387,
  9832111001112389001112983, 9932111001121993001123919, 4442111001124441001214441, 6442111001126441001144261]

private theorem b111_21_ok : b111_21.all validRow = true := rfl

private def b111_22 : List ℕ := [
  7442111001114427001121447, 9442111001114249001129441, 5542111001124551001215451, 6542111001124561001142651,
  8542111001124581001128451, 9542111001112549001124951, 7642111001112467001127461, 8642111001124681001128641,
  7742111001112477001112747, 9742111001114297001121947, 8842111001142881001428811, 9842111001114829001129841]

private theorem b111_22_ok : b111_22.all validRow = true := rfl

private def b111_23 : List ℕ := [
  5552111001512551001515251, 7552111001121557001125571, 8552111001125581001155821, 6652111001126561001156261,
  7652111001112567001115267, 9652111001112569001115269, 8752111001112857001118527, 9752111001112597001115297,
  8852111001152881001158821, 9952111001112959001115299, 6662111001126661001266611, 8662111001126861001128661]

private theorem b111_23_ok : b111_23.all validRow = true := rfl

private def b111_24 : List ℕ := [
  9662111001161269001162619, 7762111001112677001116277, 8762111001118267001121867, 9862111001112689001116289,
  9962111001119269001121699, 7772111001112777001127177, 9772111001112779001112977, 8872111001118827001127881,
  9872111001112789001112897, 8882111001881821001888121, 9982111001112899001121899, 9992111001119299001129991]

private theorem b111_24_ok : b111_24.all validRow = true := rfl

private def b111_25 : List ℕ := [
  4333111001131343001134313, 5333111001131353001133513, 7333111001113337001113373, 8333111001133183001133381,
  4433111001134143001143143, 6433111001113643001131463, 7433111001114733001117433, 9433111001113349001119343,
  5533111001115533001131553, 6533111001115363001115633, 8533111001133851001135831, 9533111001113953001133159]

private theorem b111_25_ok : b111_25.all validRow = true := rfl

private def b111_26 : List ℕ := [
  7633111001116337001131763, 8633111001113863001118363, 7733111001113773001131737, 9733111001113379001113793,
  8833111001113883001131883, 9833111001118339001118393, 5443111001134541001141453, 6443111001144163001146143,
  8443111001134481001134841, 9443111001114349001114493, 5543111001115453001135451, 7543111001114573001114753]

private theorem b111_26_ok : b111_26.all validRow = true := rfl

private def b111_27 : List ℕ := [
  8543111001115843001138451, 6643111001136461001143661, 7643111001116347001116473, 9643111001114693001116439,
  8743111001114837001114873, 9743111001114397001114937, 8843111001118483001188413, 9943111001113949001139491,
  6553111001151653001155613, 7553111001113557001115573, 9553111001115539001135159, 6653111001116653001136651]

private theorem b111_27_ok : b111_27.all validRow = true := rfl

private def b111_28 : List ℕ := [
  8653111001115683001116853, 9653111001113569001116593, 7753111001115773001151737, 8753111001113587001131857,
  9853111001113859001115839, 9953111001113599001115399, 7663111001113667001116637, 8663111001161683001168361,
  7763111001117367001117673, 9763111001116937001119673, 8863111001118863001138681, 9863111001116893001119863]

private theorem b111_28_ok : b111_28.all validRow = true := rfl

private def b111_29 : List ℕ := [
  8773111001113787001113877, 9773111001113797001117379, 8873111001113887001118783, 9973111001113997001117939,
  9883111001118893001181839, 9983111001113899001118993, 4444111001144441001444411, 5444111001415441001514441,
  7444111001114447001141447, 8444111001414481001444181, 6544111001145461001445161, 7544111001115447001145741]

private theorem b111_29_ok : b111_29.all validRow = true := rfl

private def b111_30 : List ℕ := [
  9544111001114549001115449, 6644111001146461001164461, 8644111001144681001146841, 9644111001116449001141649,
  7744111001141477001147417, 8744111001147841001184471, 9844111001114489001114849, 9944111001119449001141949,
  5554111001154551001455151, 6554111001154561001154651, 8554111001154581001155841, 9554111001154159001155149]

private theorem b111_30_ok : b111_30.all validRow = true := rfl

private def b111_31 : List ℕ := [
  7654111001114567001114657, 8654111001146581001148561, 7754111001114577001141757, 9754111001114759001115497,
  8854111001158481001158841, 9854111001114859001145189, 6664111001146661001461661, 7664111001141667001146671,
  9664111001116469001149661, 8764111001141867001146781, 9764111001114697001116749, 8864111001146881001148681]

private theorem b111_31_ok : b111_31.all validRow = true := rfl

private def b111_32 : List ℕ := [
  9964111001114969001116499, 7774111001117477001147717, 8774111001147187001148177, 9874111001114987001117489,
  9974111001119947001149917, 8884111001184881001188841, 9884111001148981001149881, 9994111001114999001119949,
  5555111001551551005151551, 7555111001515571001551157, 8555111001155851001158551, 6655111001516651001551661]

private theorem b111_32_ok : b111_32.all validRow = true := rfl

private def b111_33 : List ℕ := [
  7655111001115567001115657, 9655111001151569001151659, 8755111001115857001157851, 9755111001115579001115759,
  8855111001185851001515881, 9955111001115599001151599, 6665111001516661001615661, 8665111001156681001165861,
  9665111001116569001116659, 7765111001115767001117657, 8765111001118567001151687, 9865111001116859001118569]

private theorem b111_33_ok : b111_33.all validRow = true := rfl

private def b111_34 : List ℕ := [
  9965111001119659001161599, 7775111001117757001157771, 9775111001117579001117759, 8875111001118857001158187,
  9875111001115789001115879, 8885111001158881001188581, 9985111001115899001118599, 9995111001119959001151999,
  7666111001166617001611667, 8666111001166861001616861, 7766111001116677001161767, 9766111001169761001171669]

private theorem b111_34_ok : b111_34.all validRow = true := rfl

private def b111_35 : List ℕ := [
  8866111001188661001618681, 9866111001168169001168619, 8776111001117867001161877, 9776111001116977001117679,
  8876111001116887001118867, 9976111001119697001161997, 9886111001116889001118869, 9986111001116989001118969,
  7777111001177717001771177, 8777111001117877001178717, 9877111001118779001118797, 9977111001117799001119779]

private theorem b111_35_ok : b111_35.all validRow = true := rfl

private def b111_36 : List ℕ := [
  8887111001718881001781881, 9887111001117889001118987, 9997111001119799001171999, 8888111001881881008181881,
  9988111001188991001189189, 9998111001189919001191899]

private theorem b111_36_ok : b111_36.all validRow = true := rfl

private def b111 : CheckedBlock :=
  ⟨b111_0 ++ b111_1 ++ b111_2 ++ b111_3 ++ b111_4 ++ b111_5 ++ b111_6 ++ b111_7 ++ b111_8 ++ b111_9 ++ b111_10 ++ b111_11 ++ b111_12 ++ b111_13 ++ b111_14 ++ b111_15 ++ b111_16 ++ b111_17 ++ b111_18 ++ b111_19 ++ b111_20 ++ b111_21 ++ b111_22 ++ b111_23 ++ b111_24 ++ b111_25 ++ b111_26 ++ b111_27 ++ b111_28 ++ b111_29 ++ b111_30 ++ b111_31 ++ b111_32 ++ b111_33 ++ b111_34 ++ b111_35 ++ b111_36, by simp only [List.all_append, b111_0_ok, b111_1_ok, b111_2_ok, b111_3_ok, b111_4_ok, b111_5_ok, b111_6_ok, b111_7_ok, b111_8_ok, b111_9_ok, b111_10_ok, b111_11_ok, b111_12_ok, b111_13_ok, b111_14_ok, b111_15_ok, b111_16_ok, b111_17_ok, b111_18_ok, b111_19_ok, b111_20_ok, b111_21_ok, b111_22_ok, b111_23_ok, b111_24_ok, b111_25_ok, b111_26_ok, b111_27_ok, b111_28_ok, b111_29_ok, b111_30_ok, b111_31_ok, b111_32_ok, b111_33_ok, b111_34_ok, b111_35_ok, b111_36_ok, Bool.and_self]⟩

private def b112_0 : List ℕ := [
  222211001202221002012221, 322211000112223000122231, 522211000122251000125221, 622211000162221000221261,
  822211000128221000212281, 922211000121229000122219, 432211000124123000124213, 532211000112253000115223,
  732211000112237000112327, 832211000121283000123821, 442211000142421000241421, 642211000126241000126421]

private theorem b112_0_ok : b112_0.all validRow = true := rfl

private def b112_1 : List ℕ := [
  742211000112247000122147, 942211000112249000112429, 552211000215521000252151, 652211000122561000122651,
  852211000125821000128521, 952211000121259000125219, 762211000121267000122167, 862211000122861000128621,
  772211000121727000127217, 972211000112279000112297, 882211000182821000212881, 982211000112289000122819]

private theorem b112_1_ok : b112_1.all validRow = true := rfl

private def b112_2 : List ℕ := [
  333211000113233000121333, 433211000121343000123143, 633211000112363000113623, 733211000112337000113327,
  933211000112339000113329, 543211000112543000121453, 643211000112643000116243, 843211000112843000118423,
  943211000112349000114329, 553211000115523000121553, 753211000112573000115237, 853211000112583000115823]

private theorem b112_2_ok : b112_2.all validRow = true := rfl

private def b112_3 : List ℕ := [
  663211000112663000123661, 763211000116273000121367, 963211000116239000116293, 873211000113287000118273,
  973211000112397000113279, 883211000121883000128813, 993211000112939000119293, 444211000144241000241441,
  544211000124541000125441, 744211000121447000124147, 844211000142841000184241, 654211000124561000125641]

private theorem b112_3_ok : b112_3.all validRow = true := rfl

private def b112_4 : List ℕ := [
  754211000121547000125471, 954211000112459000114259, 664211000126461000126641, 864211000126481000128461,
  964211000114269000121469, 774211000114277000117427, 874211000114827000118247, 984211000118249000118429,
  994211000114299000119429, 555211000125551000155251, 655211000125651000126551, 855211000128551000152851]

private theorem b112_4_ok : b112_4.all validRow = true := rfl

private def b112_5 : List ℕ := [
  955211000112559000115259, 765211000112657000116257, 865211000126851000152681, 775211000112577000112757,
  975211000112759000115279, 885211000182851000185821, 985211000112589000112859, 666211000216661000616261,
  766211000126761000161267, 966211000116269000126691, 876211000112687000116827, 976211000112967000116279]

private theorem b112_5_ok : b112_5.all validRow = true := rfl

private def b112_6 : List ℕ := [
  886211000128861000162881, 996211000116929000126199, 777211000117727000127717, 877211000112787000112877,
  987211000118297000118927, 997211000112799000112979, 888211000188281000288181, 988211000121889000128189,
  999211000119299000119929, 3222211001221223001222231, 4222211001222241001242221, 6222211001262221002162221]

private theorem b112_6_ok : b112_6.all validRow = true := rfl

private def b112_7 : List ℕ := [
  7222211001122227001212227, 9222211001222129001222219, 3322211001132223001223231, 5322211001221523001222513,
  6322211001122263001122623, 8322211001122283001128223, 9322211001122923001212293, 4422211001242421001422241,
  5422211001242251001252421, 7422211001122427001212427, 8422211001224281001282241, 6522211001222561001222651]

private theorem b112_7_ok : b112_7.all validRow = true := rfl

private def b112_8 : List ℕ := [
  7522211001152227001221527, 9522211001122259001122529, 6622211001262621002166221, 8622211001222681001226821,
  9622211001122269001162229, 7722211001127227001222717, 8722211001122287001128227, 9822211001221289001228219,
  9922211001129229001221299, 4332211001132423001142233, 5332211001122533001125323, 7332211001123327001127323]

private theorem b112_8_ok : b112_8.all validRow = true := rfl

private def b112_9 : List ℕ := [
  8332211001128233001132823, 4432211001124423001142243, 6432211001122643001142263, 7432211001122437001123247,
  9432211001123429001124239, 5532211001125253001152523, 6532211001126253001126523, 8532211001125283001125823,
  9532211001125329001125923, 7632211001122367001123267, 8632211001122683001126283, 7732211001172273001177223]

private theorem b112_9_ok : b112_9.all validRow = true := rfl

private def b112_10 : List ℕ := [
  9732211001122397001122739, 8832211001128823001182283, 9832211001122389001122983, 5442211001244521001245421,
  6442211001242641001244261, 8442211001224481001228441, 9442211001122449001124429, 5542211001225541001252451,
  7542211001145227001154227, 8542211001224851001228541, 6642211001226461001246261, 7642211001122467001122647]

private theorem b112_10_ok : b112_10.all validRow = true := rfl

private def b112_11 : List ℕ := [
  9642211001124269001142269, 8742211001128247001128427, 9742211001122749001124297, 8842211001228841001288421,
  9942211001142929001149229, 6552211001265521001525261, 7552211001152527001221557, 9552211001125259001125529,
  6652211001226651001252661, 8652211001226581001226851, 9652211001122659001125629, 7752211001122757001127527]

private theorem b112_11_ok : b112_11.all validRow = true := rfl

private def b112_12 : List ℕ := [
  8752211001122587001122857, 9852211001221589001225891, 9952211001122599001159229, 7662211001126627001166227,
  8662211001226681001226861, 7762211001162277001162727, 9762211001122679001127629, 8862211001228861001262881,
  9862211001128629001226189, 8772211001128727001178227, 9772211001127297001172279, 8872211001122887001128287]

private theorem b112_12_ok : b112_12.all validRow = true := rfl

private def b112_13 : List ℕ := [
  9972211001122997001129729, 9882211001128289001182289, 9982211001122899001128299, 3333211001132333001233313,
  4333211001142333001214333, 6333211001132633001133263, 7333211001127333001137233, 9333211001129333001132393,
  5433211001124353001125343, 6433211001126343001132463, 8433211001123483001124833, 9433211001123349001123439]

private theorem b112_13_ok : b112_13.all validRow = true := rfl

private def b112_14 : List ℕ := [
  5533211001123553001155233, 7533211001132753001133257, 8533211001125833001132583, 6633211001136623001163263,
  7633211001123637001132673, 9633211001123693001132639, 8733211001123873001127383, 9733211001123379001123739,
  8833211001123883001128383, 9933211001123399001132993, 4443211001124443001144243, 5443211001144523001154243]

private theorem b112_14_ok : b112_14.all validRow = true := rfl

private def b112_15 : List ℕ := [
  7443211001124437001127443, 8443211001142483001144823, 6543211001124653001145623, 7543211001125473001127453,
  9543211001124593001135429, 6643211001146263001162463, 8643211001126483001126843, 9643211001124369001124639,
  7743211001123477001123747, 8743211001123487001132487, 9843211001124983001128349, 9943211001124993001129439]

private theorem b112_15_ok : b112_15.all validRow = true := rfl

private def b112_16 : List ℕ := [
  5553211001215553001255153, 6553211001125653001126553, 8553211001128553001155823, 9553211001125359001125539,
  7653211001123567001125763, 8653211001156823001158263, 7753211001127537001127573, 9753211001123597001125379,
  8853211001128583001158823, 9853211001123589001128539, 6663211001126663001162663, 7663211001123667001127663]

private theorem b112_16_ok : b112_16.all validRow = true := rfl

private def b112_17 : List ℕ := [
  9663211001123669001126693, 8763211001123867001126387, 9763211001126397001126973, 8863211001188263001218683,
  9963211001123699001126399, 7773211001123777001127773, 8773211001127837001128737, 9873211001123879001123897,
  9973211001123979001127993, 8883211001281883001283881, 9883211001138829001182893, 9993211001123999001129399]

private theorem b112_17_ok : b112_17.all validRow = true := rfl

private def b112_18 : List ℕ := [
  4444211001424441002444411, 6444211001442641001464241, 7444211001241447001244471, 9444211001124449001144249,
  5544211001245451001254541, 6544211001246451001264451, 8544211001248451001258441, 9544211001142549001144529,
  7644211001124647001241467, 8644211001246481001246841, 7744211001127447001144277, 9744211001124749001144279]

private theorem b112_18_ok : b112_18.all validRow = true := rfl

private def b112_19 : List ℕ := [
  8844211001284841001424881, 9844211001148249001182449, 5554211001245551001255451, 7554211001155247001215457,
  8554211001248551001258451, 6654211001246561001254661, 7654211001125647001126457, 9654211001124659001125469,
  8754211001148527001158247, 9754211001124597001124759, 8854211001284851001285481, 9954211001125499001129459]

private theorem b112_19_ok : b112_19.all validRow = true := rfl

private def b112_20 : List ℕ := [
  6664211001466261001624661, 8664211001266841001268461, 9664211001126649001162649, 7764211001142677001146727,
  8764211001124687001124867, 9864211001124869001146829, 9964211001124699001124969, 7774211001142777001174727,
  9774211001124797001127947, 8874211001182487001182847, 9874211001124789001124987, 8884211001248881001824881]

private theorem b112_20_ok : b112_20.all validRow = true := rfl

private def b112_21 : List ℕ := [
  9984211001128499001128949, 9994211001219949001294199, 6555211001255651001525561, 7555211001125557001155527,
  9555211001125559001155529, 6655211001526561001565261, 8655211001255861001265581, 9655211001125569001155629,
  7755211001127557001152757, 8755211001125857001128557, 9855211001152589001155829, 9955211001125599001129559]

private theorem b112_21_ok : b112_21.all validRow = true := rfl

private def b112_22 : List ℕ := [
  7665211001152667001156627, 8665211001256681001258661, 7765211001125767001126577, 9765211001125679001126579,
  8865211001258681001286581, 9865211001126859001158629, 8775211001127587001127857, 9775211001125797001127957,
  8875211001152887001158827, 9975211001129957001152799, 9885211001188259001188529, 9985211001125899001128599]

private theorem b112_22_ok : b112_22.all validRow = true := rfl

private def b112_23 : List ℕ := [
  6666211001666261002661661, 7666211001126667001266761, 9666211001126669001162669, 8766211001128667001162687,
  9766211001166729001166927, 8866211001268681001626881, 9966211001162969001166929, 7776211001127767001167277,
  8776211001126787001162877, 9876211001126897001128697, 9976211001127969001129679, 8886211001268881001286881]

private theorem b112_23_ok : b112_23.all validRow = true := rfl

private def b112_24 : List ℕ := [
  9886211001126889001168829, 9996211001126999001129699, 7777211001172777001177277, 9777211001172797001197277,
  8877211001182787001187287, 9877211001128779001128977, 8887211001188287001278881, 9987211001128979001128997,
  9997211001179929001197929, 9888211001128889001182889, 9988211001128899001129889, 9999211001199929001291999]

private theorem b112_24_ok : b112_24.all validRow = true := rfl

private def b112 : CheckedBlock :=
  ⟨b112_0 ++ b112_1 ++ b112_2 ++ b112_3 ++ b112_4 ++ b112_5 ++ b112_6 ++ b112_7 ++ b112_8 ++ b112_9 ++ b112_10 ++ b112_11 ++ b112_12 ++ b112_13 ++ b112_14 ++ b112_15 ++ b112_16 ++ b112_17 ++ b112_18 ++ b112_19 ++ b112_20 ++ b112_21 ++ b112_22 ++ b112_23 ++ b112_24, by simp only [List.all_append, b112_0_ok, b112_1_ok, b112_2_ok, b112_3_ok, b112_4_ok, b112_5_ok, b112_6_ok, b112_7_ok, b112_8_ok, b112_9_ok, b112_10_ok, b112_11_ok, b112_12_ok, b112_13_ok, b112_14_ok, b112_15_ok, b112_16_ok, b112_17_ok, b112_18_ok, b112_19_ok, b112_20_ok, b112_21_ok, b112_22_ok, b112_23_ok, b112_24_ok, Bool.and_self]⟩

private def b113_0 : List ℕ := [
  333311000313133000313331, 533311000133153000133351, 633311000113363000131363, 833311000113383000133183,
  933311000113933000131933, 443311000114343000134341, 543311000113453000115343, 743311000113437000131437,
  843311000113843000114833, 653311000115363000116533, 753311000113357000113537, 953311000113359000113539]

private theorem b113_0_ok : b113_0.all validRow = true := rfl

private def b113_1 : List ℕ := [
  663311000136163000136361, 863311000113683000116833, 963311000113963000116933, 773311000117373000133717,
  873311000113783000113837, 983311000113983000131839, 993311000131939000133919, 444311000141443000144341,
  644311000114643000116443, 744311000114473000114743, 944311000114493000131449, 554311000114553000143551]

private theorem b113_1_ok : b113_1.all validRow = true := rfl

private def b113_2 : List ℕ := [
  654311000135461000136541, 854311000118453000118543, 954311000114593000134591, 764311000113467000113647,
  864311000116483000118463, 774311000114377000114773, 974311000113497000113749, 884311000114883000118843,
  984311000113489000118493, 555311000115553000151553, 755311000113557000135571, 855311000115853000135581]

private theorem b113_2_ok : b113_2.all validRow = true := rfl

private def b113_3 : List ℕ := [
  665311000115663000135661, 765311000113567000113657, 965311000115693000115963, 875311000115783000115837,
  975311000113759000113957, 885311000115883000118583, 995311000115399000119359, 666311000116663000163661,
  866311000136861000138661, 966311000116639000136691, 776311000117673000117763, 876311000116387000118673]

private theorem b113_3_ok : b113_3.all validRow = true := rfl

private def b113_4 : List ℕ := [
  986311000118369000136189, 996311000113969000116993, 777311000113777000117773, 977311000113779000113797,
  887311000117883000118387, 987311000117389000117839, 888311000183881000188831, 998311000113899000113989,
  999311000119993000139199, 3333311001133333001331333, 5333311001133533001135333, 6333311001133633001163333]

private theorem b113_4_ok : b113_4.all validRow = true := rfl

private def b113_5 : List ℕ := [
  8333311001183333001313383, 9333311001133933001313339, 4433311001143433001144333, 5433311001153343001313453,
  7433311001173343001173433, 8433311001133843001138433, 6533311001133653001135363, 7533311001133357001133537,
  9533311001133359001135339, 6633311001136363001136633, 8633311001133683001136383, 9633311001133963001136339]

private theorem b113_5_ok : b113_5.all validRow = true := rfl

private def b113_6 : List ℕ := [
  7733311001137337001137733, 8733311001133387001133837, 9833311001133893001138393, 9933311001139393001319933,
  4443311001134443001144343, 6443311001143643001164343, 7443311001134437001143347, 9443311001143943001144393,
  5543311001145533001154353, 6543311001135643001143563, 8543311001134583001135483, 9543311001133459001135439]

private theorem b113_6_ok : b113_6.all validRow = true := rfl

private def b113_7 : List ℕ := [
  7643311001133467001134673, 8643311001134863001136483, 7743311001133477001137743, 9743311001133479001133947,
  8843311001134883001138483, 9843311001134389001139483, 5553311001153553001315553, 7553311001137553001153573,
  8553311001135853001153853, 6653311001135663001156633, 7653311001135367001136357, 9653311001133659001135963]

private theorem b113_7_ok : b113_7.all validRow = true := rfl

private def b113_8 : List ℕ := [
  8753311001133857001135837, 9753311001133579001137953, 8853311001138853001158383, 9953311001133959001139539,
  6663311001163663001366163, 8663311001166383001166833, 9663311001166393001169633, 7763311001133677001137673,
  8763311001137863001138367, 9863311001133689001136389, 9963311001136939001163993, 7773311001133777001177733]

private theorem b113_8_ok : b113_8.all validRow = true := rfl

private def b113_9 : List ℕ := [
  9773311001137937001137973, 8873311001137883001173883, 9873311001133789001133897, 8883311001138883001318883,
  9983311001133989001183939, 9993311001139993001193399, 5444311001144453001345441, 6444311001144643001344461,
  8444311001144483001348441, 9444311001134449001144349, 5544311001345451001345541, 7544311001144357001144537]

private theorem b113_9_ok : b113_9.all validRow = true := rfl

private def b113_10 : List ℕ := [
  8544311001145843001148453, 6644311001346461001346641, 7644311001134467001143647, 9644311001134649001136449,
  8744311001134487001143487, 9744311001134479001143749, 8844311001184483001441883, 9944311001143949001144399,
  6554311001154563001154653, 7554311001134557001145537, 9554311001134559001145359, 6654311001156643001165643]

private theorem b113_10_ok : b113_10.all validRow = true := rfl

private def b113_11 : List ℕ := [
  8654311001154863001156483, 9654311001135469001136459, 7754311001137457001137547, 8754311001134587001135847,
  9854311001143589001145983, 9954311001139549001143959, 7664311001134667001136647, 8664311001148663001166483,
  7764311001136477001146773, 9764311001134697001134769, 8864311001184683001346881, 9864311001138649001148963]

private theorem b113_11_ok : b113_11.all validRow = true := rfl

private def b113_12 : List ℕ := [
  8774311001134787001134877, 9774311001134977001137749, 8874311001143887001148387, 9974311001143799001174399,
  9884311001138849001148839, 9984311001134989001139849, 5555311001555153003551551, 6555311001155653001156553,
  8555311001515583001518553, 9555311001155953001355591, 7655311001135657001136557, 8655311001155863001158653]

private theorem b113_12_ok : b113_12.all validRow = true := rfl

private def b113_13 : List ℕ := [
  7755311001153577001155377, 9755311001135597001139557, 8855311001188553001355881, 9855311001135859001138559,
  6665311001166563001516663, 7665311001136567001156367, 9665311001136659001156369, 8765311001136587001138567,
  9765311001136579001137569, 8865311001158683001158863, 9965311001135699001135969, 7775311001135777001153777]

private theorem b113_13_ok : b113_13.all validRow = true := rfl

private def b113_14 : List ℕ := [
  8775311001138757001157837, 9875311001135879001137859, 9975311001135997001137959, 8885311001185883001358881,
  9885311001138589001158389, 9995311001135999001139959, 6666311001166663001366661, 8666311001366861001618663,
  9666311001136669001166639, 7766311001136767001137667, 8766311001138667001168637, 9866311001136869001163689]

private theorem b113_14_ok : b113_14.all validRow = true := rfl

private def b113_15 : List ℕ := [
  9966311001136699001136969, 7776311001137677001137767, 9776311001163977001167937, 8876311001138867001183687,
  9876311001136897001137869, 8886311001386881001868183, 9986311001139869001163989, 9996311001136999001169939,
  8777311001138777001173787, 9777311001137977001173779, 8877311001137887001183877, 9977311001139779001173979]

private theorem b113_15_ok : b113_15.all validRow = true := rfl

private def b113_16 : List ℕ := [
  9887311001137889001138987, 9987311001138979001138997, 8888311001883881008118883, 9888311001188389001188839,
  9998311001138999001139989, 9999311001199993001399199]

private theorem b113_16_ok : b113_16.all validRow = true := rfl

private def b113 : CheckedBlock :=
  ⟨b113_0 ++ b113_1 ++ b113_2 ++ b113_3 ++ b113_4 ++ b113_5 ++ b113_6 ++ b113_7 ++ b113_8 ++ b113_9 ++ b113_10 ++ b113_11 ++ b113_12 ++ b113_13 ++ b113_14 ++ b113_15 ++ b113_16, by simp only [List.all_append, b113_0_ok, b113_1_ok, b113_2_ok, b113_3_ok, b113_4_ok, b113_5_ok, b113_6_ok, b113_7_ok, b113_8_ok, b113_9_ok, b113_10_ok, b113_11_ok, b113_12_ok, b113_13_ok, b113_14_ok, b113_15_ok, b113_16_ok, Bool.and_self]⟩

private def b114_0 : List ℕ := [
  544411000144451000144541, 644411000144461000414461, 844411000144481000184441, 944411000144941000149441,
  554411000145451000451541, 754411000114547000144751, 854411000154841000185441, 664411000646411000664141,
  764411000114467000116447, 964411000114649000141649, 874411000114487000114847, 974411000114479000114749]

private theorem b114_0_ok : b114_0.all validRow = true := rfl

private def b114_1 : List ℕ := [
  884411000484181000814841, 994411000141499000149419, 655411000155461000165541, 755411000115547000145517,
  955411000115459000149551, 665411000145661000156641, 865411000145681000145861, 965411000114659000115469,
  775411000114577000114757, 875411000118457000141587, 985411000114859000115849, 995411000114599000115499]

private theorem b114_1_ok : b114_1.all validRow = true := rfl

private def b114_2 : List ℕ := [
  766411000141667000146617, 866411000146681000166841, 776411000116747000141677, 976411000114679000114769,
  886411000148861000164881, 986411000114689000116849, 877411000118747000177481, 977411000114797000117497,
  887411000147881000148781, 997411000114799000114997, 988411000114889000148891, 998411000119489000119849]

private theorem b114_2_ok : b114_2.all validRow = true := rfl

private def b114_3 : List ℕ := [
  4444411001444441004441441, 5444411001454441001544441, 7444411001447441001474441, 8444411001444481001844441,
  6544411001454461001465441, 7544411001444571001445417, 9544411001154449001414549, 6644411001444661001464461,
  8644411001464481001648441, 9644411001416449001446941, 7744411001144477001444771, 8744411001418447001444187]

private theorem b114_3_ok : b114_3.all validRow = true := rfl

private def b114_4 : List ℕ := [
  9844411001414849001418449, 9944411001144499001194449, 5554411001554451004455151, 6554411001446551001456451,
  8554411001445581001454851, 9554411001155449001415459, 7654411001144657001154467, 8654411001458461001458641,
  7754411001144757001145747, 9754411001145479001145497, 8854411001458841001488451, 9854411001144589001145849]

private theorem b114_4_ok : b114_4.all validRow = true := rfl

private def b114_5 : List ℕ := [
  6664411001466461001646461, 7664411001144667001446167, 9664411001441669001446169, 8764411001144867001146487,
  9764411001146947001164479, 8864411001446881001486841, 9964411001149469001169449, 7774411001174477001177447,
  8774411001144877001148747, 9874411001144879001149487, 9974411001147499001149749, 8884411001488481001848841]

private theorem b114_5_ok : b114_5.all validRow = true := rfl

private def b114_6 : List ℕ := [
  9884411001144889001148489, 9994411001414999001499149, 5555411004155551004515551, 7555411001155457001451557,
  8555411001545581001555481, 6655411001455661001456561, 7655411001154567001156457, 9655411001145659001146559,
  8755411001158457001455781, 9755411001154579001195547, 8855411001485581001554881, 9955411001149559001155499]

private theorem b114_6_ok : b114_6.all validRow = true := rfl

private def b114_7 : List ℕ := [
  6665411001465661001645661, 8665411001465861001468561, 9665411001146569001164659, 7765411001147567001156747,
  8765411001146857001156847, 9865411001145689001156849, 9965411001149569001154969, 7775411001157747001457177,
  9775411001145797001147579, 8875411001148857001154887, 9875411001145789001145897, 8885411001458881001488581]

private theorem b114_7_ok : b114_7.all validRow = true := rfl

private def b114_8 : List ℕ := [
  9985411001145899001148599, 9995411001145999001194959, 7666411001461667001466167, 8666411001646681001646861,
  7766411001176647001466177, 9766411001146679001146697, 8866411001488661001668481, 9866411001146869001164689,
  8776411001146787001146877, 9776411001146779001146797, 8876411001148687001148867, 9976411001146799001147969]

private theorem b114_8_ok : b114_8.all validRow = true := rfl

private def b114_9 : List ℕ := [
  9886411001186489001418689, 9986411001146989001149689, 7777411001417777001477771, 8777411001477187001477871,
  9877411001147897001147987, 9977411001147997001149779, 8887411001488871001748881, 9887411001147889001148879,
  9997411001149979001179499, 8888411001884881001888841, 9988411001148989001194889, 9998411001148999001149989]

private theorem b114_9_ok : b114_9.all validRow = true := rfl

private def b114 : CheckedBlock :=
  ⟨b114_0 ++ b114_1 ++ b114_2 ++ b114_3 ++ b114_4 ++ b114_5 ++ b114_6 ++ b114_7 ++ b114_8 ++ b114_9, by simp only [List.all_append, b114_0_ok, b114_1_ok, b114_2_ok, b114_3_ok, b114_4_ok, b114_5_ok, b114_6_ok, b114_7_ok, b114_8_ok, b114_9_ok, Bool.and_self]⟩

private def b115_0 : List ℕ := [
  555511001550551001555051, 655511000165551000515651, 855511000155581000155851, 955511000511559000515519,
  765511000115657000155167, 865511000155861000185651, 775511000115757000155717, 975511000115597000119557,
  885511000158581000588151, 985511000115589000115859, 666511000166561000566161, 766511000116657000151667]

private theorem b115_0_ok : b115_0.all validRow = true := rfl

private def b115_1 : List ℕ := [
  966511000156619000156691, 876511000151687000156781, 976511000115679000115769, 886511000168851000185681,
  996511000116959000119569, 777511000115777000117577, 877511000115877000118757, 987511000115879000115987,
  997511000115979000117959, 888511000158881000588811, 988511000118589000158189, 999511000159199000191599]

private theorem b115_1_ok : b115_1.all validRow = true := rfl

private def b115_2 : List ℕ := [
  6555511001556551001655551, 7555511001555157001555571, 9555511001555159001555951, 6655511001555661001556561,
  8655511001555861001558561, 9655511001155569001155659, 7755511001155577001157557, 8755511001555187001555781,
  9855511001155859001185559, 9955511001515599001551959, 7665511001156567001516657, 8665511001568561001658561]

private theorem b115_2_ok : b115_2.all validRow = true := rfl

private def b115_3 : List ℕ := [
  7765511001176557001517567, 9765511001155697001155967, 8865511001556881001558681, 9865511001155689001158569,
  8775511001158757001175857, 9775511001155977001157579, 8875511001158587001188557, 9975511001155997001159597,
  9885511001185589001185859, 9985511001155899001195589, 6666511005166661006616651, 7666511001165667001166567]

private theorem b115_3_ok : b115_3.all validRow = true := rfl

private def b115_4 : List ℕ := [
  9666511001166569001616569, 8766511001166857001186657, 9766511001156769001157669, 8866511001566881001588661,
  9966511001156699001195669, 7776511001165777001175677, 8776511001167587001168757, 9876511001157869001158679,
  9976511001156997001157699, 8886511001586881001588681, 9886511001165889001168859, 9996511001196959001199659]

private theorem b115_4_ok : b115_4.all validRow = true := rfl

private def b115_5 : List ℕ := [
  7777511001571777001757771, 9777511001157977001159777, 8877511001175887001185787, 9877511001157987001158977,
  8887511001158887001188587, 9987511001157899001158799, 9997511001159997001179599, 9888511001185889001581889,
  9988511001159889001589981, 9999511001599919001919959]

private theorem b115_5_ok : b115_5.all validRow = true := rfl

private def b115 : CheckedBlock :=
  ⟨b115_0 ++ b115_1 ++ b115_2 ++ b115_3 ++ b115_4 ++ b115_5, by simp only [List.all_append, b115_0_ok, b115_1_ok, b115_2_ok, b115_3_ok, b115_4_ok, b115_5_ok, Bool.and_self]⟩

private def b116_0 : List ℕ := [
  666611001660661001666061, 866611000166861000666811, 966611000166169000166619, 776611000616717000617761,
  876611000116687000116867, 986611000116689000118669, 996611000116969000161969, 777611000167177000167771,
  977611000116797000117679, 887611000118687000168781, 987611000116789000118967, 888611000188681000188861]

private theorem b116_0_ok : b116_0.all validRow = true := rfl

private def b116_1 : List ℕ := [
  998611000116989000119689, 999611000119699000161999, 6666611006661661060666611, 8666611001686661006166681,
  9666611001616669001661669, 7766611001166677001167667, 8766611001166687001616687, 9866611001616689001668619,
  9966611001166969001169669, 7776611001176767001177667, 9776611001166779001167697, 8876611001188667001661887]

private theorem b116_1_ok : b116_1.all validRow = true := rfl

private def b116_2 : List ℕ := [
  9876611001166987001167689, 8886611001688681001688861, 9986611001168969001186699, 9996611001619699001696199,
  8777611001176787001178767, 9777611001176779001176797, 8877611001168877001187687, 9977611001167799001197697,
  9887611001167889001168789, 9987611001167899001168799, 8888611006188881008188861, 9888611001188689001688189]

private theorem b116_2_ok : b116_2.all validRow = true := rfl

private def b116_3 : List ℕ := [
  9998611001169899001198699, 9999611001196999001199699]

private theorem b116_3_ok : b116_3.all validRow = true := rfl

private def b116 : CheckedBlock :=
  ⟨b116_0 ++ b116_1 ++ b116_2 ++ b116_3, by simp only [List.all_append, b116_0_ok, b116_1_ok, b116_2_ok, b116_3_ok, Bool.and_self]⟩

private def b117_0 : List ℕ := [
  877711000117787000117877, 977711000117779000117797, 887711000118787000178187, 997711000117979000119797,
  988711000117889000118897, 998711000117899000117989, 7777711001777717001777771, 8777711001177877001717787,
  9877711001177987001178977, 9977711001177997001179779, 8887711001178887001187887, 9887711001178897001187897]

private theorem b117_0_ok : b117_0.all validRow = true := rfl

private def b117_1 : List ℕ := [
  9997711001179979001197799, 8888711001788881008178881, 9988711001189789001189879, 9998711001179989001187999]

private theorem b117_1_ok : b117_1.all validRow = true := rfl

private def b117 : CheckedBlock :=
  ⟨b117_0 ++ b117_1, by simp only [List.all_append, b117_0_ok, b117_1_ok, Bool.and_self]⟩

private def b118_0 : List ℕ := [
  888811001880881008088811, 988811000181889000188189, 999811000189199000191899, 9888811001881889001888189,
  9988811001188899001818989, 9999811001189999001198999]

private theorem b118_0_ok : b118_0.all validRow = true := rfl

private def b118 : CheckedBlock := ⟨b118_0, b118_0_ok⟩

private def b119_0 : List ℕ := [
  999911000191999001099199, 9999911001199999001991999]

private theorem b119_0_ok : b119_0.all validRow = true := rfl

private def b119 : CheckedBlock := ⟨b119_0, b119_0_ok⟩

private def b122_0 : List ℕ := [
  222221020222021022202021, 422221000224221002022421, 522221000225221002220521, 722221000212227000221227,
  822221000282221000822221, 332221000122323000213223, 432221000142223000212243, 632221000122263000126223,
  732221000122273000122327, 932221000123229000129223, 542221000224251000225241, 642221000222461000224261]

private theorem b122_0_ok : b122_0.all validRow = true := rfl

private def b122_1 : List ℕ := [
  842221000222841000228421, 942221000222149000222419, 552221000522251000522521, 752221000122527000225217,
  852221000225821000228251, 662221000226621000262261, 762221000122267000126227, 962221000126229000162229,
  872221000122827000212827, 972221000122279000212297, 882221000228281000282281, 992221000122299000122929]

private theorem b122_1_ok : b122_1.all validRow = true := rfl

private def b122_2 : List ℕ := [
  333221000123323000132233, 533221000122533000132523, 633221000122363000126233, 833221000122833000132283,
  933221000122393000123239, 443221000122443000144223, 543221000122453000125243, 743221000122347000122743,
  843221000124823000182243, 653221000122653000152623, 753221000122753000123527, 953221000122953000123259]

private theorem b122_2_ok : b122_2.all validRow = true := rfl

private def b122_3 : List ℕ := [
  663221000122663000162263, 863221000126823000162823, 963221000122693000122963, 773221000123727000177223,
  873221000122387000128237, 983221000122389000122839, 993221000122399000122939, 444221000242441002044421,
  644221000224461000244261, 744221000124247000124427, 944221000122449000124249, 554221000242551000245251]

private theorem b122_3_ok : b122_3.all validRow = true := rfl

private def b122_4 : List ℕ := [
  654221000225461000226451, 854221000228451000245821, 954221000124529000125429, 764221000212467000224617,
  864221000228461000242681, 774221000122477000124277, 974221000122497000124297, 884221000224881000228841,
  984221000122489000122849, 555221000255251000555221, 755221000122557000125527, 855221000225581000258521]

private theorem b122_4_ok : b122_4.all validRow = true := rfl

private def b122_5 : List ℕ := [
  665221000262651000265261, 765221000125627000126257, 965221000125269000152629, 875221000125287000128257,
  975221000122579000122597, 885221000228581000252881, 995221000122599000125299, 666221000266261000626261,
  866221000262681000266281, 966221000162269000162629, 776221000162277000162727, 876221000122867000126827]

private theorem b122_5_ok : b122_5.all validRow = true := rfl

private def b122_6 : List ℕ := [
  986221000122869000128629, 996221000129629000192629, 777221000122777000127277, 977221000127297000129277,
  887221000122887000128287, 987221000122789000127289, 888221000228881000282881, 998221000129289000182929,
  999221000212999000221999, 2222221200222221202022221, 3222221002222123002222321, 5222221002222251002225221]

private theorem b122_6_ok : b122_6.all validRow = true := rfl

private def b122_7 : List ℕ := [
  6222221002222621002226221, 8222221002222281002228221, 9222221001222229002212229, 4322221002124223002223421,
  5322221001222253001222523, 7322221001222723001232227, 8322221002122823002223281, 4422221002422241002422421,
  6422221002226241002226421, 7422221001422227002122427, 9422221001224229001422229, 5522221002252251002525221]

private theorem b122_7_ok : b122_7.all validRow = true := rfl

private def b122_8 : List ℕ := [
  6522221002225621002226251, 8522221002228521002252821, 9522221001222259002122259, 7622221001222267002126227,
  8622221002268221002622821, 7722221002122277002172227, 9722221001222279001222729, 8822221002282281002882221,
  9822221001222829001822229, 3332221001223323001322323, 4332221001222433001224233, 6332221001222633001223263]

private theorem b122_8_ok : b122_8.all validRow = true := rfl

private def b122_9 : List ℕ := [
  7332221001222373001223237, 9332221001222393001223329, 5432221001422523001452223, 6432221001222643001242623,
  8432221001222483001224823, 9432221001222493001222943, 5532221001252523001522253, 7532221001222537001223527,
  8532221001222583001222853, 6632221001226263001226623, 7632221001226237001262237, 9632221001222693001226293]

private theorem b122_9_ok : b122_9.all validRow = true := rfl

private def b122_10 : List ℕ := [
  8732221001228273001228327, 9732221001223279001227329, 8832221001822823001828223, 9932221001222993001229329,
  4442221002224441002242441, 5442221002252441002422451, 7442221001442227002124247, 8442221002242841002244821,
  6542221002242651002246521, 7542221001224257001245227, 9542221001224259001224529, 6642221002224661002226461]

private theorem b122_10_ok : b122_10.all validRow = true := rfl

private def b122_11 : List ℕ := [
  8642221002224681002224861, 9642221001224269001242629, 7742221001272247001274227, 8742221001222847001224287,
  9842221001228429001242289, 9942221001222499001224299, 5552221002255251002555221, 6552221002252651002255621,
  8552221002225581002225851, 9552221001225529001252259, 7652221001222567001226257, 8652221002225681002252681]

private theorem b122_11_ok : b122_11.all validRow = true := rfl

private def b122_12 : List ℕ := [
  7752221001222757001225727, 9752221001222597001222957, 8852221002258821002285821, 9852221001282529001528229,
  6662221002666221006226621, 7662221001222667001626227, 9662221001226629001262269, 8762221001282627001286227,
  9762221001222679001222769, 8862221002268281002288261, 9962221001226299001229269, 7772221001222777001227277]

private theorem b122_12_ok : b122_12.all validRow = true := rfl

private def b122_13 : List ℕ := [
  8772221001228277001272287, 9872221001222789001227829, 9972221001227299001227929, 8882221002288281002288821,
  9882221001222889001282289, 9992221001929229002192299, 3333221001322333001323233, 5333221001223533001232353,
  6333221001223633001233263, 8333221001228333001283323, 9333221001232339001232393, 4433221001234243001244233]

private theorem b122_13_ok : b122_13.all validRow = true := rfl

private def b122_14 : List ℕ := [
  5433221001224533001232453, 7433221001223437001224337, 8433221001232843001238423, 6533221001226353001232563,
  7533221001223357001223753, 9533221001223953001225933, 6633221001236623001262363, 8633221001223683001223863,
  9633221001223693001226339, 7733221001223773001227337, 8733221001227833001228373, 9833221001228393001232389]

private theorem b122_14_ok : b122_14.all validRow = true := rfl

private def b122_15 : List ℕ := [
  9933221001223939001223993, 4443221001244423002124443, 6443221001242643001244263, 7443221001223447001224347,
  9443221001223449001224439, 5543221001254523001425253, 6543221001225643001245623, 8543221001228543001248253,
  9543221001223459001223549, 7643221001224637001224673, 8643221001224863001226483, 7743221001227437001232477]

private theorem b122_15_ok : b122_15.all validRow = true := rfl

private def b122_16 : List ℕ := [
  9743221001223749001224739, 8843221001284823001288423, 9843221001223489001224389, 5553221001255253001522553,
  7553221001252357001255237, 8553221001528253001558223, 6653221001225663001252663, 7653221001227563001232657,
  9653221001223569001225963, 8753221001223587001223857, 9753221001225397001227539, 8853221001225883001228583]

private theorem b122_16_ok : b122_16.all validRow = true := rfl

private def b122_17 : List ℕ := [
  9953221001229359001235929, 6663221001226663001266263, 8663221001226683001268623, 9663221001229663001236629,
  7763221001223767001226377, 8763221001223687001223867, 9863221001223689001226983, 9963221001226993001229369,
  7773221001223777001237727, 9773221001223977001227379, 8873221001228783001228837, 9873221001223879001223897]

private theorem b122_17_ok : b122_17.all validRow = true := rfl

private def b122_18 : List ℕ := [
  8883221001228883001288823, 9983221001228399001228993, 9993221001229939001229993, 5444221002444251002445241,
  6444221002244461002426441, 8444221002244841002284441, 9444221001244249001244429, 5544221002245541002254451,
  7544221001242457001254427, 8544221002248451002428451, 6644221002244661002246641, 7644221001244627001246247]

private theorem b122_18_ok : b122_18.all validRow = true := rfl

private def b122_19 : List ℕ := [
  9644221001244629001246249, 8744221001242487001248427, 9744221001224479001229447, 8844221002244881002284481,
  9944221001429249001442299, 6554221002245561002246551, 7554221001245527001252457, 9554221001225459001245529,
  6654221002426651002456261, 8654221002245681002245861, 9654221001226549001242569, 7754221001224577001227547]

private theorem b122_19_ok : b122_19.all validRow = true := rfl

private def b122_20 : List ℕ := [
  8754221001224857001228457, 9854221001224859001225849, 9954221001224599001225949, 7664221001264267001266247,
  8664221002248661002264861, 7764221001224677001224767, 9764221001224967001226479, 8864221002248681002248861,
  9864221001224869001242869, 8774221001227847001272847, 9774221001227497001242977, 8874221001224887001284287]

private theorem b122_20_ok : b122_20.all validRow = true := rfl

private def b122_21 : List ℕ := [
  9974221001227949001242979, 9884221001224889001228489, 9984221001228949001229489, 5555221002255551002555251,
  6555221002265551002552651, 8555221002255581002285551, 9555221001225559001255259, 7655221001225657001226557,
  8655221002255681002256851, 7755221001225577001552277, 9755221001225579001225759, 8855221002285581002582581]

private theorem b122_21_ok : b122_21.all validRow = true := rfl

private def b122_22 : List ℕ := [
  9855221001225589001255829, 6665221002526661002562661, 7665221001256267001266527, 9665221001266259001526269,
  8765221001225687001226857, 9765221001225769001227659, 8865221002265881002285861, 9965221001226959001269529,
  7775221001252777001272577, 8775221001225787001252877, 9875221001225879001225897, 9975221001225997001229597]

private theorem b122_22_ok : b122_22.all validRow = true := rfl

private def b122_23 : List ℕ := [
  8885221002288581002588281, 9885221001228589001285289, 9995221001225999001259299, 6666221002662661006266621,
  8666221002266861002626861, 9666221001262669001266269, 7766221001226677001226767, 8766221001226867001268627,
  9866221001262869001286269, 9966221001226699001266929, 7776221001267727001277267, 9776221001226779001226977]

private theorem b122_23_ok : b122_23.all validRow = true := rfl

private def b122_24 : List ℕ := [
  8876221001262887001268287, 9876221001226789001228679, 8886221002286881002288681, 9986221001226899001229689,
  9996221001269299001269929, 8777221001727287001727827, 9777221001227797001227977, 8877221001227887001278287,
  9977221001227979001277299, 9887221001228789001228987, 9987221001229897001272899, 8888221008882821088880221]

private theorem b122_24_ok : b122_24.all validRow = true := rfl

private def b122_25 : List ℕ := [
  9888221001228889001288829, 9998221001292989001299289, 9999221001229999001292999]

private theorem b122_25_ok : b122_25.all validRow = true := rfl

private def b122 : CheckedBlock :=
  ⟨b122_0 ++ b122_1 ++ b122_2 ++ b122_3 ++ b122_4 ++ b122_5 ++ b122_6 ++ b122_7 ++ b122_8 ++ b122_9 ++ b122_10 ++ b122_11 ++ b122_12 ++ b122_13 ++ b122_14 ++ b122_15 ++ b122_16 ++ b122_17 ++ b122_18 ++ b122_19 ++ b122_20 ++ b122_21 ++ b122_22 ++ b122_23 ++ b122_24 ++ b122_25, by simp only [List.all_append, b122_0_ok, b122_1_ok, b122_2_ok, b122_3_ok, b122_4_ok, b122_5_ok, b122_6_ok, b122_7_ok, b122_8_ok, b122_9_ok, b122_10_ok, b122_11_ok, b122_12_ok, b122_13_ok, b122_14_ok, b122_15_ok, b122_16_ok, b122_17_ok, b122_18_ok, b122_19_ok, b122_20_ok, b122_21_ok, b122_22_ok, b122_23_ok, b122_24_ok, b122_25_ok, Bool.and_self]⟩

private def b123_0 : List ℕ := [
  433321000123433000231433, 533321000132533000133253, 733321000123373000123733, 833321000123833000132383,
  443321000124343000124433, 643321000124363000124633, 743321000124337000127343, 943321000123439000123493,
  553321000123553000125353, 653321000123653000135623, 853321000123583000123853, 953321000123593000123953]

private theorem b123_0_ok : b123_0.all validRow = true := rfl

private def b123_1 : List ℕ := [
  763321000123637000126337, 863321000123863000132863, 773321000123377000123737, 973321000123379000123397,
  883321000128833000138283, 983321000123983000128339, 544321000124543000142453, 644321000124643000126443,
  844321000148243000182443, 944321000123449000124349, 554321000125453000142553, 754321000123457000123547]

private theorem b123_1_ok : b123_1.all validRow = true := rfl

private def b123_2 : List ℕ := [
  854321000124853000145283, 664321000164623000214663, 764321000124367000124673, 964321000124693000126349,
  874321000124783000127843, 974321000123479000124739, 884321000128483000184823, 994321000123499000129439,
  655321000152563000156253, 755321000125753000135257, 955321000125539000129553, 665321000126653000156623]

private theorem b123_2_ok : b123_2.all validRow = true := rfl

private def b123_3 : List ℕ := [
  865321000125683000125863, 965321000125639000125693, 775321000123757000125737, 875321000125387000127583,
  985321000129853000132589, 995321000125399000129539, 766321000123667000127663, 866321000126683000128663,
  776321000123677000127637, 976321000126397000126739, 886321000128683000186283, 986321000126839000128693]

private theorem b123_3_ok : b123_3.all validRow = true := rfl

private def b123_4 : List ℕ := [
  877321000123787000127837, 977321000127739000127973, 887321000123887000128837, 997321000123979000123997,
  988321000128389000128983, 998321000123989000128399, 4333321001233433001234333, 5333321001253333001323533,
  7333321001233373001273333, 8333321001238333001283333, 4433321001243343001244333, 6433321001326343001342633]

private theorem b123_4_ok : b123_4.all validRow = true := rfl

private def b123_5 : List ℕ := [
  7433321001233437001233473, 9433321001233439001233493, 5533321001255333001332553, 6533321001233563001233653,
  8533321001235383001235833, 9533321001233539001233593, 7633321001233763001236337, 8633321001236383001326383,
  7733321001233377001237373, 9733321001237393001273933, 8833321001238383001238833, 9833321001233983001283339]

private theorem b123_5_ok : b123_5.all validRow = true := rfl

private def b123_6 : List ℕ := [
  5443321001234543001244533, 6443321001234463001243643, 8443321001234843001243483, 9443321001234349001234439,
  5543321001245353001253453, 7543321001234537001235473, 8543321001234853001245833, 6643321001236643001243663,
  7643321001233647001234367, 9643321001236439001239643, 8743321001234837001234873, 9743321001233497001234379]

private theorem b123_6_ok : b123_6.all validRow = true := rfl

private def b123_7 : List ℕ := [
  8843321001238843001243883, 9943321001233949001239943, 6553321001235653001236553, 7553321001235573001255337,
  9553321001235539001235593, 6653321001325663001326653, 8653321001236583001253683, 9653321001233569001235369,
  7753321001233577001253377, 8753321001233587001237853, 9853321001235389001239583, 9953321001233599001239593]

private theorem b123_7_ok : b123_7.all validRow = true := rfl

private def b123_8 : List ℕ := [
  7663321001266337001266373, 8663321001263863001268633, 7763321001236737001237763, 9763321001236397001237963,
  8863321001236883001238683, 9863321001238693001269383, 8773321001237387001237783, 9773321001233779001237739,
  8873321001233887001283873, 9973321001237939001237993, 9883321001238893001283389, 9983321001233899001239839]

private theorem b123_8_ok : b123_8.all validRow = true := rfl

private def b123_9 : List ℕ := [
  4444321001424443002414443, 5444321001244543001442453, 7444321001244437001424347, 8444321001244483001284443,
  6544321001246543001265443, 7544321001234547001235447, 9544321001235449001244359, 6644321001264643001426643,
  8644321001244863001442863, 9644321001236449001246943, 7744321001234747001243477, 8744321001248347001284473]

private theorem b123_9_ok : b123_9.all validRow = true := rfl

private def b123_10 : List ℕ := [
  9844321001238449001244839, 9944321001239449001244993, 5554321001254553001255453, 6554321001254653001256543,
  8554321001248553001284553, 9554321001235459001243559, 7654321001234657001245763, 8654321001245683001245863,
  7754321001234577001234757, 9754321001234759001235497, 8854321001245883001258483, 9854321001238459001243859]

private theorem b123_10_ok : b123_10.all validRow = true := rfl

private def b123_11 : List ℕ := [
  6664321001264663001624663, 7664321001236467001246367, 9664321001246369001246639, 8764321001234687001238647,
  9764321001234769001234967, 8864321001264883001268843, 9964321001234969001243969, 7774321001234777001247737,
  8774321001234787001237487, 9874321001234789001237849, 9974321001234799001237499, 8884321001288843001482883]

private theorem b123_11_ok : b123_11.all validRow = true := rfl

private def b123_12 : List ℕ := [
  9884321001234889001243889, 9994321001239499001249939, 5555321001552553001555523, 7555321001253557001255357,
  8555321001285553001552583, 6655321001255663001265653, 7655321001255367001256573, 9655321001235569001235659,
  8755321001253587001257853, 9755321001257359001257953, 8855321001285853001528853, 9955321001253599001255939]

private theorem b123_12_ok : b123_12.all validRow = true := rfl

private def b123_13 : List ℕ := [
  6665321001266563001566263, 8665321001256863001265863, 9665321001235669001236659, 7765321001236757001237567,
  8765321001235867001236857, 9865321001238659001253689, 9965321001236959001239569, 7775321001237757001273757,
  9775321001235977001257397, 8875321001235887001253887, 9875321001235789001235879, 8885321001288853001825883]

private theorem b123_13_ok : b123_13.all validRow = true := rfl

private def b123_14 : List ℕ := [
  9985321001238599001258993, 9995321001235999001239599, 7666321001236667001263667, 8666321001662863001666823,
  7766321001263677001263767, 9766321001236769001263697, 8866321001266883001286683, 9866321001266389001266893,
  8776321001236787001237867, 9776321001236797001237967, 8876321001238687001263887, 9976321001236979001239697]

private theorem b123_14_ok : b123_14.all validRow = true := rfl

private def b123_15 : List ℕ := [
  9886321001286839001286983, 9986321001283969001286399, 7777321001727377001727773, 8777321001237877001273787,
  9877321001237897001239877, 9977321001277993001279937, 8887321001287883001288783, 9887321001238789001273889,
  9997321001293979001297399, 8888321001888283002818883, 9988321001238989001288939, 9998321001238999001239899]

private theorem b123_15_ok : b123_15.all validRow = true := rfl

private def b123 : CheckedBlock :=
  ⟨b123_0 ++ b123_1 ++ b123_2 ++ b123_3 ++ b123_4 ++ b123_5 ++ b123_6 ++ b123_7 ++ b123_8 ++ b123_9 ++ b123_10 ++ b123_11 ++ b123_12 ++ b123_13 ++ b123_14 ++ b123_15, by simp only [List.all_append, b123_0_ok, b123_1_ok, b123_2_ok, b123_3_ok, b123_4_ok, b123_5_ok, b123_6_ok, b123_7_ok, b123_8_ok, b123_9_ok, b123_10_ok, b123_11_ok, b123_12_ok, b123_13_ok, b123_14_ok, b123_15_ok, Bool.and_self]⟩

private def b124_0 : List ℕ := [
  444421000444421002444401, 544421000244451000424451, 744421000124447000144247, 844421000244481000244841,
  654421000244561000254461, 754421000142547000154247, 954421000124459000144259, 664421000246641000424661,
  864421000244861000248461, 964421000142469000144629, 774421000124477000127447, 874421000124847000218447]

private theorem b124_0_ok : b124_0.all validRow = true := rfl

private def b124_1 : List ℕ := [
  984421000124489000128449, 994421000129449000142949, 555421000525541000542551, 655421000245561000255641,
  855421000245851000255841, 955421000142559000145259, 765421000124567000126457, 865421000245681000264581,
  775421000124577000142757, 975421000124759000125497, 885421000245881000248851, 985421000128549000142589]

private theorem b124_1_ok : b124_1.all validRow = true := rfl

private def b124_2 : List ℕ := [
  666421000246661000266641, 766421000164267000164627, 966421000124669000162649, 876421000126487000128467,
  976421000124679000124769, 886421000248861000264881, 996421000124699000126499, 777421000124777000127747,
  877421000127487000128477, 987421000124897000124987, 997421000124799000124979, 888421000284881000288481]

private theorem b124_2_ok : b124_2.all validRow = true := rfl

private def b124_3 : List ℕ := [
  988421000128489000148829, 999421000129499000192499, 4444421002444441004442441, 6444421004244641004426441,
  7444421001244447002444147, 9444421001444249002144449, 5544421002445451004245541, 6544421002445461002644451,
  8544421002445481002448451, 9544421001244459001245449, 7644421001244647001264447, 8644421002444681002446481]

private theorem b124_3_ok : b124_3.all validRow = true := rfl

private def b124_4 : List ℕ := [
  7744421001247447001424477, 9744421001244479001424497, 8844421002444881002844481, 9844421001248449001424849,
  5554421002545451002554451, 7554421001424557001425547, 8554421002445581002458451, 6654421002446651002465641,
  7654421001244567001254467, 9654421001245649001246459, 8754421001244857001245847, 9754421001244759001245479]

private theorem b124_4_ok : b124_4.all validRow = true := rfl

private def b124_5 : List ℕ := [
  8854421002445881002448581, 9954421001294459001424959, 6664421002646641004264661, 8664421002448661002466481,
  9664421001264649001442669, 7764421001246477001246747, 8764421001244687001268447, 9864421001246489001248469,
  9964421001244699001246499, 7774421001244777001427747, 9774421001244797001247479, 8874421001248847001284487]

private theorem b124_5_ok : b124_5.all validRow = true := rfl

private def b124_6 : List ℕ := [
  9874421001244879001244987, 8884421002448881002488481, 9984421001244989001249489, 9994421001249499001299449,
  6555421002455561002545561, 7555421001245557001254557, 9555421001255549001452559, 6655421002456651002465651,
  8655421002455681002456581, 9655421001264559001265549, 7755421001247557001254577, 8755421001255847001258457]

private theorem b124_6_ok : b124_6.all validRow = true := rfl

private def b124_7 : List ℕ := [
  9855421001245589001284559, 9955421001249559001254959, 7665421001254667001264657, 8665421002458661002466851,
  7765421001245767001246757, 9765421001246579001247569, 8865421002458681002486581, 9865421001245689001246589,
  8775421001245877001248757, 9775421001245779001247759, 8875421001248857001258487, 9975421001245799001247599]

private theorem b124_7_ok : b124_7.all validRow = true := rfl

private def b124_8 : List ℕ := [
  9885421001248589001248859, 9985421001254899001289459, 6666421002466661002664661, 7666421001246667001264667,
  9666421001266469001426669, 8766421001246867001264687, 9766421001246697001267649, 8866421002466881002468861,
  9966421001249669001264699, 7776421001247767001276747, 8776421001247867001264787, 9876421001246879001248697]

private theorem b124_8_ok : b124_8.all validRow = true := rfl

private def b124_9 : List ℕ := [
  9976421001246997001247699, 8886421002468881002684881, 9886421001248869001264889, 9996421001296499001296949,
  7777421001247777001277477, 9777421001247797001297477, 8877421001287487001427887, 9877421001247879001248977,
  8887421001288487001428887, 9987421001248799001248979, 9997421001249799001427999, 9888421001284889001288849]

private theorem b124_9_ok : b124_9.all validRow = true := rfl

private def b124_10 : List ℕ := [
  9988421001298489001298849, 9999421001249999001294999]

private theorem b124_10_ok : b124_10.all validRow = true := rfl

private def b124 : CheckedBlock :=
  ⟨b124_0 ++ b124_1 ++ b124_2 ++ b124_3 ++ b124_4 ++ b124_5 ++ b124_6 ++ b124_7 ++ b124_8 ++ b124_9 ++ b124_10, by simp only [List.all_append, b124_0_ok, b124_1_ok, b124_2_ok, b124_3_ok, b124_4_ok, b124_5_ok, b124_6_ok, b124_7_ok, b124_8_ok, b124_9_ok, b124_10_ok, Bool.and_self]⟩

private def b125_0 : List ℕ := [
  555521000255551000555251, 755521000255517000255571, 855521000255851000258551, 665521000256561000256651,
  765521000152567000152657, 965521000125659000155269, 875521000152857000158527, 975521000125597000152597,
  885521000258581000288551, 995521000125959000152599, 666521000256661000625661, 866521000265861000285661]

private theorem b125_0_ok : b125_0.all validRow = true := rfl

private def b125_1 : List ℕ := [
  966521000125669000156269, 776521000126757000127657, 876521000125687000126857, 986521000126859000128659,
  996521000159629000169259, 777521000125777000152777, 977521000127579000127597, 887521000125887000128857,
  987521000125789000125897, 888521000288851000528881, 998521000125899000128599, 999521000129959000195929]

private theorem b125_1_ok : b125_1.all validRow = true := rfl

private def b125_2 : List ℕ := [
  5555521002555551050555521, 6555521002555561005255561, 8555521005285551005525581, 9555521001255559001555259,
  7655521001255567001265557, 8655521002856551005256851, 7755521001255757001552757, 9755521001255759001257559,
  8855521002555881002558581, 9855521001258559001525859, 6665521002556661002566561, 7665521001265657001266557]

private theorem b125_2_ok : b125_2.all validRow = true := rfl

private def b125_3 : List ℕ := [
  9665521001256659001525669, 8765521001255687001256587, 9765521001255679001255967, 8865521002558861002565881,
  9965521001259569001259659, 7775521001277557001527577, 8775521001257587001525787, 9875521001257589001257859,
  9975521001255799001255997, 8885521002885581005285881, 9885521001258589001285859, 9995521001525999001529599]

private theorem b125_3_ok : b125_3.all validRow = true := rfl

private def b125_4 : List ℕ := [
  6666521002566661002666561, 8666521002656681002656861, 9666521002156669002516669, 7766521001266757001275667,
  8766521001256687001256867, 9866521001266589001286569, 9966521001259669001265969, 7776521001256777001265777,
  9776521001256797001259677, 8876521001256887001286587, 9876521001256897001257689, 8886521002588681002658881]

private theorem b125_4_ok : b125_4.all validRow = true := rfl

private def b125_5 : List ℕ := [
  9986521001256989001259689, 9996521001526999001562999, 8777521001257787001257877, 9777521001259777001275779,
  8877521001258787001258877, 9977521001259977001275979, 9887521001275889001285789, 9987521001257989001275899,
  8888521005882881008528881, 9888521001258889001588289, 9998521001259899001289599, 9999521002199959002599199]

private theorem b125_5_ok : b125_5.all validRow = true := rfl

private def b125 : CheckedBlock :=
  ⟨b125_0 ++ b125_1 ++ b125_2 ++ b125_3 ++ b125_4 ++ b125_5, by simp only [List.all_append, b125_0_ok, b125_1_ok, b125_2_ok, b125_3_ok, b125_4_ok, b125_5_ok, Bool.and_self]⟩

private def b126_0 : List ℕ := [
  766621000166627000266671, 866621000266681000268661, 776621000162677000167267, 976621000126967000127669,
  886621000268861000288661, 986621000128669000166289, 877621000127867000128677, 977621000127679000162779,
  887621000182687000182867, 997621000129769000129967, 988621000162889000268189, 998621000126989000128969]

private theorem b126_0_ok : b126_0.all validRow = true := rfl

private def b126_1 : List ℕ := [
  7666621001662667001666627, 8666621002666861006286661, 7766621001266677001266767, 9766621001626769001627669,
  8866621002686861006286681, 9866621001266869001268669, 8776621001276687001276867, 9776621001266779001276679,
  8876621001268867001626887, 9976621001266799001276969, 9886621001628689001688629, 9986621001266899001269869]

private theorem b126_1_ok : b126_1.all validRow = true := rfl

private def b126_2 : List ℕ := [
  7777621001276777001277677, 8777621001267787001268777, 9877621001267789001267897, 9977621001269797001277699,
  8887621001826887001828867, 9887621001268789001276889, 9997621001267999001276999, 8888621006288881008286881,
  9988621001268899001288699, 9998621001289969001296899]

private theorem b126_2_ok : b126_2.all validRow = true := rfl

private def b126 : CheckedBlock :=
  ⟨b126_0 ++ b126_1 ++ b126_2, by simp only [List.all_append, b126_0_ok, b126_1_ok, b126_2_ok, Bool.and_self]⟩

private def b127_0 : List ℕ := [
  777721000277177000727717, 877721000127877000172787, 987721000172987000179287, 997721000127979000127997,
  888721000182887000188827, 988721000128879000128987, 999721000172999000192799, 7777721001727777002777717,
  9777721001727779001727797, 8877721001278787001287787, 9877721001277879001277897, 8887721001287887001288877]

private theorem b127_0_ok : b127_0.all validRow = true := rfl

private def b127_1 : List ℕ := [
  9987721001278799001278997, 9997721001279997001297799, 9888721001298887001728889, 9988721001278899001287899,
  9999721001299979001799929]

private theorem b127_1_ok : b127_1.all validRow = true := rfl

private def b127 : CheckedBlock :=
  ⟨b127_0 ++ b127_1, by simp only [List.all_append, b127_0_ok, b127_1_ok, Bool.and_self]⟩

private def b128_0 : List ℕ := [
  888821000828881000882881, 998821000182899000188299, 999821000182999000189929, 8888821008288881008888821,
  9888821002881889002888189, 9998821001298989001828999, 9999821001299899001299989]

private theorem b128_0_ok : b128_0.all validRow = true := rfl

private def b128 : CheckedBlock := ⟨b128_0, b128_0_ok⟩

private def b133_0 : List ℕ := [
  333331000313333000331333, 433331000134333000143333, 633331000133633000136333, 733331000133337000133733,
  933331000139333000313933, 543331000133543000134353, 643331000134363000136343, 843331000133843000138433,
  943331000133349000133439, 553331000135353000135533, 753331000137353000153337, 853331000133583000133853]

private theorem b133_0_ok : b133_0.all validRow = true := rfl

private def b133_1 : List ℕ := [
  663331000163363000163633, 763331000133673000136337, 963331000133963000136393, 873331000133387000133873,
  973331000133379000137339, 883331000183383000188333, 993331000133993000139339, 444331000134443000143443,
  544331000145433000153443, 744331000133447000134437, 844331000143483000144383, 654331000135463000136453]

private theorem b133_1_ok : b133_1.all validRow = true := rfl

private def b133_2 : List ℕ := [
  754331000134753000135347, 954331000134359000134593, 664331000136463000163643, 864331000134683000136483,
  964331000133649000134369, 774331000137437000137743, 874331000134837000134873, 984331000134839000138349,
  994331000133499000133949, 555331000355513000535351, 655331000153563000156353, 855331000155383000155833]

private theorem b133_2_ok : b133_2.all validRow = true := rfl

private def b133_3 : List ℕ := [
  955331000133559000135593, 765331000133657000135367, 865331000138563000156833, 775331000137537000137573,
  975331000133597000135937, 885331000185833000188533, 985331000135389000135893, 666331000166363000316663,
  766331000163367000163637, 966331000133669000136693, 876331000138637000138763, 976331000133697000133769]

private theorem b133_3_ok : b133_3.all validRow = true := rfl

private def b133_4 : List ℕ := [
  886331000136883000138683, 996331000136399000136993, 777331000137737000173773, 877331000133877000137387,
  987331000137983000138739, 997331000133979000137399, 888331000138883000188833, 988331000138389000138893,
  999331000133999000139939, 3333331003331333003333133, 4333331001343333003133433, 6333331001336333001363333]

private theorem b133_4_ok : b133_4.all validRow = true := rfl

private def b133_5 : List ℕ := [
  7333331001333733001337333, 9333331001333393001339333, 5433331001333543001334353, 6433331001334363001334633,
  8433331001333483001334833, 9433331001334339001334393, 5533331001335533001533533, 7533331001333357001333537,
  8533331001333583001353383, 6633331001333663001366333, 7633331001336337001337363, 9633331001333963001336339]

private theorem b133_5_ok : b133_5.all validRow = true := rfl

private def b133_6 : List ℕ := [
  8733331001337383001733383, 9733331001339337001393373, 8833331001333883001833383, 9933331001333993001339339,
  4443331003144343003344431, 5443331001334453001345343, 7443331001334743001337443, 8443331001338443001384343,
  6543331001334563001336453, 7543331001333457001333547, 9543331001335349001343593, 6643331001336463001346363]

private theorem b133_6_ok : b133_6.all validRow = true := rfl

private def b133_7 : List ℕ := [
  8643331001343863001348363, 9643331001333649001334369, 7743331001334737001347337, 8743331001338473001343387,
  9843331001333489001338349, 9943331001333949001349339, 5553331001355353001355533, 6553331001335563001355363,
  8553331001335853001358353, 9553331001335953001353593, 7653331001333567001335637, 8653331001335683001338653]

private theorem b133_7_ok : b133_7.all validRow = true := rfl

private def b133_8 : List ℕ := [
  7753331001337753001353377, 9753331001333597001335379, 8853331001383583001383853, 9853331001338539001339853,
  6663331001336663001636363, 7663331001336637001337663, 9663331001333669001336963, 8763331001333687001333867,
  9763331001333679001333697, 8863331001336883001338863, 9963331001336399001336939, 7773331001333777001337377]

private theorem b133_8_ok : b133_8.all validRow = true := rfl

private def b133_9 : List ℕ := [
  8773331001337783001337873, 9873331001337389001337983, 9973331001333799001339973, 8883331001833883001883383,
  9883331001333889001383983, 9993331001333999001339399, 4444331003344441003441443, 6444331001344463001436443,
  7444331001344347001344743, 9444331001344943001434439, 5544331001345453001355443, 6544331001364453001443653]

private theorem b133_9_ok : b133_9.all validRow = true := rfl

private def b133_10 : List ℕ := [
  8544331001344583001448533, 9544331001334549001343549, 7644331001334467001343467, 8644331001346483001346843,
  7744331001334477001334747, 9744331001334947001343479, 8844331001348483001348843, 9844331001344389001348493,
  5554331001453553001535453, 7554331001335457001345537, 8554331001345583001348553, 6654331001354663001356463]

private theorem b133_10_ok : b133_10.all validRow = true := rfl

private def b133_11 : List ℕ := [
  7654331001335647001336457, 9654331001334569001343569, 8754331001335847001338457, 9754331001335497001335749,
  8854331001348583001385843, 9954331001335949001353949, 6664331001364663001366643, 8664331001366483001366843,
  9664331001336469001336649, 7764331001336747001337647, 8764331001336487001338647, 9864331001343689001349683]

private theorem b133_11_ok : b133_11.all validRow = true := rfl

private def b133_12 : List ℕ := [
  9964331001334969001336499, 7774331001347377001374377, 9774331001334797001347397, 8874331001343887001348387,
  9874331001337489001338479, 8884331001388483001438883, 9984331001338499001343899, 9994331001349993001394993,
  6555331001535563001536553, 7555331001335557001355357, 9555331001395553001535539, 6655331001365563001535663]

private theorem b133_12_ok : b133_12.all validRow = true := rfl

private def b133_13 : List ℕ := [
  8655331001355863001365583, 9655331001355693001356539, 7755331001357537001357753, 8755331001353857001358537,
  9855331001338559001355983, 9955331001355399001393559, 7665331001335667001336567, 8665331001536683001635863,
  7765331001353767001356737, 9765331001336579001336597, 8865331001385863001583863, 9865331001335689001335869]

private theorem b133_13_ok : b133_13.all validRow = true := rfl

private def b133_14 : List ℕ := [
  8775331001358377001375783, 9775331001335797001335977, 8875331001338587001353887, 9975331001339759001359739,
  9885331001335889001358983, 9985331001335899001335989, 6666331001366663003663661, 7666331001366367001366763,
  9666331001366639001366693, 8766331001363867001366837, 9766331001363679001366397, 8866331001368683001386863]

private theorem b133_14_ok : b133_14.all validRow = true := rfl

private def b133_15 : List ℕ := [
  9966331001339669001369369, 7776331001373677001376377, 8776331001336877001363787, 9876331001337689001338679,
  9976331001336799001336997, 8886331001386883001888633, 9886331001368839001369883, 9996331001339969001393969,
  7777331001373777001377377, 9777331001337779001337977, 8877331001338787001338877, 9877331001373789001377983]

private theorem b133_15_ok : b133_15.all validRow = true := rfl

private def b133_16 : List ℕ := [
  8887331001388837001388873, 9987331001337899001337989, 9997331001379993001393979, 9888331001838983001883389,
  9988331001389893001399883, 9999331001393999001399399]

private theorem b133_16_ok : b133_16.all validRow = true := rfl

private def b133 : CheckedBlock :=
  ⟨b133_0 ++ b133_1 ++ b133_2 ++ b133_3 ++ b133_4 ++ b133_5 ++ b133_6 ++ b133_7 ++ b133_8 ++ b133_9 ++ b133_10 ++ b133_11 ++ b133_12 ++ b133_13 ++ b133_14 ++ b133_15 ++ b133_16, by simp only [List.all_append, b133_0_ok, b133_1_ok, b133_2_ok, b133_3_ok, b133_4_ok, b133_5_ok, b133_6_ok, b133_7_ok, b133_8_ok, b133_9_ok, b133_10_ok, b133_11_ok, b133_12_ok, b133_13_ok, b133_14_ok, b133_15_ok, b133_16_ok, Bool.and_self]⟩

private def b134_0 : List ℕ := [
  444431000441443000444341, 644431000164443000346441, 744431000174443000341447, 944431000144349000144439,
  554431000145543000154543, 654431000144563000145463, 854431000144583000158443, 954431000135449000144539,
  764431000136447000143467, 864431000146843000184463, 774431000137447000143477, 974431000134947000143947]

private theorem b134_0_ok : b134_0.all validRow = true := rfl

private def b134_1 : List ℕ := [
  884431000144883000148483, 984431000134489000138449, 555431000155453000345551, 755431000145753000153457,
  855431000184553000185543, 665431000146563000164653, 765431000135467000135647, 965431000135469000135649,
  875431000134587000134857, 975431000134597000135479, 885431000148853000154883, 995431000139459000145399]

private theorem b134_1_ok : b134_1.all validRow = true := rfl

private def b134_2 : List ℕ := [
  666431000164663000166643, 866431000146683000148663, 966431000134669000136649, 776431000134677000143677,
  876431000134867000138647, 986431000136849000138469, 996431000134699000136949, 777431000134777000137477,
  977431000137947000139747, 887431000134887000148387, 987431000134789000137849, 888431000188483000188843]

private theorem b134_2_ok : b134_2.all validRow = true := rfl

private def b134_3 : List ℕ := [
  998431000134989000148399, 999431000134999000143999, 5444431001444543001445443, 6444431001444463003446441,
  8444431001444483001448443, 9444431001444493001444943, 5544431001445453003445451, 7544431001344457001434457,
  8544431001448453001484453, 6644431001646443003646441, 7644431001344647001346447, 9644431001434469001443469]

private theorem b134_3_ok : b134_3.all validRow = true := rfl

private def b134_4 : List ℕ := [
  8744431001344487001434847, 9744431001344947001434497, 8844431001848443003484841, 9944431001344949001449439,
  6554431001544563001546453, 7554431001345457001354547, 9554431001344559001345549, 6654431001456643001464563,
  8654431001445863001454683, 9654431001344569001345649, 7754431001347457001374547, 8754431001344857001348547]

private theorem b134_4_ok : b134_4.all validRow = true := rfl

private def b134_5 : List ℕ := [
  9854431001344589001344859, 9954431001344599001354499, 7664431001344667001346647, 8664431001448663001464863,
  7764431001344767001346747, 9764431001346479001347469, 8864431001448683001486843, 9864431001344869001436849,
  8774431001347487001348747, 9774431001344779001344797, 8874431001348847001384847, 9974431001344799001344979]

private theorem b134_5_ok : b134_5.all validRow = true := rfl

private def b134_6 : List ℕ := [
  9884431001348489001348849, 9984431001344899001384499, 5555431001545553004355551, 6555431001455563001455653,
  8555431001548553001554583, 9555431001345559001435559, 7655431001355647001356547, 8655431001455683001465853,
  7755431001345577001347557, 9755431001345759001345957, 8855431001485853001558483, 9855431001345859001354589]

private theorem b134_6_ok : b134_6.all validRow = true := rfl

private def b134_7 : List ℕ := [
  6665431001465663001466653, 7665431001345667001346567, 9665431001364569001366459, 8765431001354687001358647,
  9765431001346957001347569, 8865431001485683001488563, 9965431001345699001356499, 7775431001345777001347757,
  8775431001345787001347587, 9875431001345879001345987, 9975431001345997001359947, 8885431001458883001854883]

private theorem b134_7_ok : b134_7.all validRow = true := rfl

private def b134_8 : List ℕ := [
  9885431001345889001354889, 9995431001359499001394599, 6666431003646661003666461, 8666431001664863001666843,
  9666431001346669001366649, 7766431001347667001364677, 8766431001368467001436867, 9866431001368469001466389,
  9966431001349669001364969, 7776431001347767001374677, 9776431001346977001347679, 8876431001368487001368847]

private theorem b134_8_ok : b134_8.all validRow = true := rfl

private def b134_9 : List ℕ := [
  9876431001346987001348769, 8886431001684883001848863, 9986431001346899001384699, 9996431001346999001369499,
  8777431001347877001374787, 9777431001377479001377749, 8877431001374887001378847, 9977431001349977001377499,
  9887431001348987001384879, 9987431001347989001349897, 8888431001888483003848881, 9888431001348889001843889]

private theorem b134_9_ok : b134_9.all validRow = true := rfl

private def b134_10 : List ℕ := [
  9998431001394989001439989, 9999431001399499001939499]

private theorem b134_10_ok : b134_10.all validRow = true := rfl

private def b134 : CheckedBlock :=
  ⟨b134_0 ++ b134_1 ++ b134_2 ++ b134_3 ++ b134_4 ++ b134_5 ++ b134_6 ++ b134_7 ++ b134_8 ++ b134_9 ++ b134_10, by simp only [List.all_append, b134_0_ok, b134_1_ok, b134_2_ok, b134_3_ok, b134_4_ok, b134_5_ok, b134_6_ok, b134_7_ok, b134_8_ok, b134_9_ok, b134_10_ok, Bool.and_self]⟩

private def b135_0 : List ℕ := [
  655531000155653000165553, 755531000153557000155537, 955531000135559000155539, 665531000155663000165653,
  865531000155863000158563, 965531000136559000155693, 775531000135757000153757, 875531000155387000155783,
  985531000135589000135859, 995531000135599000155399, 766531000136657000163567, 866531000156683000158663]

private theorem b135_0_ok : b135_0.all validRow = true := rfl

private def b135_1 : List ℕ := [
  776531000137567000157637, 976531000135697000137659, 886531000158863000165883, 986531000136859000138569,
  877531000135787000137587, 977531000135977000137597, 887531000135887000138587, 997531000135799000135979,
  988531000153889000185893, 998531000135899000138599, 5555531001555553003555551, 7555531001553557001555573]

private theorem b135_1_ok : b135_1.all validRow = true := rfl

private def b135_2 : List ℕ := [
  8555531005355851005518553, 6655531001556563001565563, 7655531001355657001365557, 9655531001355659001555639,
  8755531001355857001535587, 9755531001355579001355759, 8855531001585583001855853, 9955531001535959001595593,
  6665531001655663001656563, 8665531001566583001568563, 9665531001356659001365659, 7765531001355677001356577]

private theorem b135_2_ok : b135_2.all validRow = true := rfl

private def b135_3 : List ℕ := [
  8765531001355867001356857, 9865531001385569001535689, 9965531001356599001369559, 7775531001355777001375757,
  9775531001375597001395577, 8875531001358857001538587, 9875531001355987001357589, 8885531001858583003558881,
  9985531001355989001359859, 9995531001355999001359959, 7666531001365667001366657, 8666531001666853001686563]

private theorem b135_3_ok : b135_3.all validRow = true := rfl

private def b135_4 : List ℕ := [
  7766531001366577001376567, 9766531001356697001357669, 8866531001566883001588663, 9866531001356689001356869,
  8776531001356877001365787, 9776531001357679001365977, 8876531001386587001386857, 9976531001357969001359679,
  9886531001358689001385869, 9986531001356899001359689, 7777531001377577001377757, 8777531001357787001375877]

private theorem b135_4_ok : b135_4.all validRow = true := rfl

private def b135_5 : List ℕ := [
  9877531001358779001358977, 9977531001359977001375799, 8887531001358887001385887, 9887531001378589001378859,
  9997531001359979001359997, 8888531001588883003588881, 9988531001385899001389589, 9998531001398599001399589]

private theorem b135_5_ok : b135_5.all validRow = true := rfl

private def b135 : CheckedBlock :=
  ⟨b135_0 ++ b135_1 ++ b135_2 ++ b135_3 ++ b135_4 ++ b135_5, by simp only [List.all_append, b135_0_ok, b135_1_ok, b135_2_ok, b135_3_ok, b135_4_ok, b135_5_ok, Bool.and_self]⟩

private def b136_0 : List ℕ := [
  666631000661663000663661, 766631000167663000366167, 966631000166693000196663, 876631000166783000167683,
  976631000136769000163679, 886631000168863000366881, 996631000166399000169369, 777631000136777000177763,
  877631000137867000167873, 987631000136879000136897, 997631000136979000137699, 888631000186883000188863]

private theorem b136_0_ok : b136_0.all validRow = true := rfl

private def b136_1 : List ℕ := [
  988631000136889000138869, 999631000136999000139969, 6666631003666661006636661, 7666631001366667001636667,
  9666631001636669001966663, 8766631001386667001636867, 9766631001366769001396667, 8866631001668683001686683,
  9966631001636699001636969, 7776631001377667001637677, 8776631001366877001367687, 9876631001367869001368967]

private theorem b136_1_ok : b136_1.all validRow = true := rfl

private def b136_2 : List ℕ := [
  9976631001366979001366997, 8886631001668883001868863, 9886631001366889001368869, 9996631001369969001639699,
  7777631001367777001376777, 9777631001377679001377967, 8877631001367887001386787, 9877631001367789001367987,
  8887631001388687001678883, 9987631001368979001369789, 9997631001379699001379969, 9888631001688893001698883]

private theorem b136_2_ok : b136_2.all validRow = true := rfl

private def b136_3 : List ℕ := [
  9988631001368989001388969, 9999631001396999001639999]

private theorem b136_3_ok : b136_3.all validRow = true := rfl

private def b136 : CheckedBlock :=
  ⟨b136_0 ++ b136_1 ++ b136_2 ++ b136_3, by simp only [List.all_append, b136_0_ok, b136_1_ok, b136_2_ok, b136_3_ok, Bool.and_self]⟩

private def b137_0 : List ℕ := [
  777731000137777000173777, 977731000173779000173977, 887731000177883000178873, 987731000138797000138977,
  888731000187883000388187, 998731000138799000139987, 999731000137999000179939, 8777731001377787001378777,
  9777731001377977001773977, 8877731001387877001737887, 9977731001379797001399777, 9887731001379887001387879]

private theorem b137_0_ok : b137_0.all validRow = true := rfl

private def b137_1 : List ℕ := [
  9987731001378799001378997, 8888731001388887001878883, 9888731001388789001389887, 9998731001378999001397989,
  9999731001397999001973999]

private theorem b137_1_ok : b137_1.all validRow = true := rfl

private def b137 : CheckedBlock :=
  ⟨b137_0 ++ b137_1, by simp only [List.all_append, b137_0_ok, b137_1_ok, Bool.and_self]⟩

private def b138_0 : List ℕ := [
  988831000138889000188389, 998831000138899000188939, 8888831008388881008888183, 9988831001838989001883989,
  9998831001389989001838999]

private theorem b138_0_ok : b138_0.all validRow = true := rfl

private def b138 : CheckedBlock := ⟨b138_0, b138_0_ok⟩

private def b139_0 : List ℕ := [
  999931000139999000199399, 9999931001399999001939999]

private theorem b139_0_ok : b139_0.all validRow = true := rfl

private def b139 : CheckedBlock := ⟨b139_0, b139_0_ok⟩

private def b144_0 : List ℕ := [
  544441004044541004404451, 644441000444461000444641, 844441000444841004044841, 944441000441449000449441,
  554441000445541000454451, 754441000414457000415447, 854441000448451000548441, 664441000446461000466441,
  764441000164447000414467, 964441000146449000164449, 874441000144847000184447, 974441000144479000144497]

private theorem b144_0_ok : b144_0.all validRow = true := rfl

private def b144_1 : List ℕ := [
  884441000488441000844841, 994441000414949000419449, 655441000455461000456451, 755441000145547000441557,
  955441000145459000145549, 665441000446561000456461, 865441000448561000465841, 965441000144569000144659,
  775441000144577000144757, 875441000145487000148457, 985441000144589000148549, 995441000145949000149459]

private theorem b144_1_ok : b144_1.all validRow = true := rfl

private def b144_2 : List ℕ := [
  766441000144667000146647, 866441000468641000486641, 776441000146477000147647, 976441000144967000146749,
  886441000446881000468841, 986441000146849000148469, 877441000147487000148747, 977441000144779000174749,
  887441000144887000184487, 997441000147949000149497, 988441000144889000184489, 998441000144899000148949]

private theorem b144_2_ok : b144_2.all validRow = true := rfl

private def b144_3 : List ℕ := [
  4444441404444041404444401, 5444441050444441054444041, 7444441001444447004414447, 8444441048044441048404441,
  6544441004446451004464451, 7544441004144457004414457, 9544441001444459001544449, 6644441004446461004446641,
  8644441004444861004464841, 9644441001444649001446449, 7744441001444477001444747, 8744441004144487004447841]

private theorem b144_3_ok : b144_3.all validRow = true := rfl

private def b144_4 : List ℕ := [
  9844441001444489001448449, 9944441004441499004441949, 5554441004454551004545451, 6554441004445561004455461,
  8554441004445851004485451, 9554441001454459001454549, 7654441001444567001444657, 8654441004445681004446581,
  7754441001454477001754447, 9754441001444759001444957, 8854441004454881004458841, 9854441001484459001544489]

private theorem b144_4_ok : b144_4.all validRow = true := rfl

private def b144_5 : List ℕ := [
  6664441004446661004464661, 7664441001464467001664447, 9664441001446469001464649, 8764441001444687001468447,
  9764441001444679001444697, 8864441004464881004484861, 9964441001449649001464949, 7774441001444777001774447,
  8774441001444787001447487, 9874441001444789001444897, 9974441001444979001447949, 8884441004448881008448841]

private theorem b144_5_ok : b144_5.all validRow = true := rfl

private def b144_6 : List ℕ := [
  9884441001448849001484849, 9994441001444999001449949, 5555441004545551050555441, 7555441001445557001545547,
  8555441004455851004558451, 6655441004456561004456651, 7655441001445567001445657, 9655441001445569001446559,
  8755441001454587001455847, 9755441001447559001449557, 8855441004455881004485581, 9955441001445599001445959]

private theorem b144_6_ok : b144_6.all validRow = true := rfl

private def b144_7 : List ℕ := [
  6665441004465661004665461, 8665441004456861004458661, 9665441001445669001446659, 7765441001454767001457647,
  8765441001445687001446587, 9865441001448569001448659, 9965441001445699001454699, 7775441001474757001477457,
  9775441001445797001447759, 8875441001445887001448857, 9875441001445879001449587, 8885441004588841004845881]

private theorem b144_7_ok : b144_7.all validRow = true := rfl

private def b144_8 : List ℕ := [
  9985441001445989001449589, 9995441001449599001459949, 7666441001644667001646647, 8666441004468661004668641,
  7766441001466747001476647, 9766441001464769001469467, 8866441004486681004648681, 9866441001446689001464689,
  8776441001447867001448767, 9776441001446779001464977, 8876441001448687001486847, 9976441001446997001447969]

private theorem b144_8_ok : b144_8.all validRow = true := rfl

private def b144_9 : List ℕ := [
  9886441001446889001684489, 9986441001446899001449869, 7777441001447777001477477, 8777441001447877001474787,
  9877441001447987001448779, 9977441001447799001449779, 8887441001488847004148887, 9887441001447889001448789,
  9997441001449979001474999, 8888441004848881004888841, 9988441001448989001488499, 9998441001484999001494989]

private theorem b144_9_ok : b144_9.all validRow = true := rfl

private def b144 : CheckedBlock :=
  ⟨b144_0 ++ b144_1 ++ b144_2 ++ b144_3 ++ b144_4 ++ b144_5 ++ b144_6 ++ b144_7 ++ b144_8 ++ b144_9, by simp only [List.all_append, b144_0_ok, b144_1_ok, b144_2_ok, b144_3_ok, b144_4_ok, b144_5_ok, b144_6_ok, b144_7_ok, b144_8_ok, b144_9_ok, Bool.and_self]⟩

private def b145_0 : List ℕ := [
  555541000545551004055551, 655541000465551000545651, 855541000558541004055581, 955541000415559000455159,
  765541000165457000415567, 865541000455681000456581, 775541000145577000145757, 975541000145759000154579,
  885541000455881000548851, 985541000145589000154589, 666541000466561000466651, 766541000154667000156467]

private theorem b145_0_ok : b145_0.all validRow = true := rfl

private def b145_1 : List ℕ := [
  966541000154669000164569, 876541000145687000146857, 976541000145679000145967, 886541000456881000468581,
  996541000145969000154699, 777541000145777000157477, 877541000154787000154877, 987541000145879000145897,
  997541000145799000149579, 888541000588481000845881, 988541000148859000158489, 999541000159499000415999]

private theorem b145_1_ok : b145_1.all validRow = true := rfl

private def b145_2 : List ℕ := [
  6555541004555561004565551, 7555541004555517005154557, 9555541001554559004551559, 6655541004655561004656551,
  8655541004565851004585561, 9655541001455569001465559, 7755541001455757001554757, 8755541001485557001545587,
  9855541001455859001485559, 9955541001455599001455959, 7665541001456657001465567, 8665541004556681004556861]

private theorem b145_2_ok : b145_2.all validRow = true := rfl

private def b145_3 : List ℕ := [
  7765541001455677001455767, 9765541001455697001456759, 8865541004558861004568581, 9865541001458659001468559,
  8775541001457857001458757, 9775541001457957001475759, 8875541001458857001548587, 9975541001457959001459597,
  9885541001488559001585489, 9985541001458599001459589, 6666541004656661005666641, 7666541001456667001466567]

private theorem b145_3_ok : b145_3.all validRow = true := rfl

private def b145_4 : List ℕ := [
  9666541001465669001466659, 8766541001456687001456867, 9766541001466957001476659, 8866541004668581004688561,
  9966541001466599001469569, 7776541001465777001547677, 8776541001456877001457867, 9876541001456789001458697,
  9976541001456799001457969, 8886541004588681004688581, 9886541001465889001648589, 9996541001499569001549699]

private theorem b145_4_ok : b145_4.all validRow = true := rfl

private def b145_5 : List ℕ := [
  7777541001475777001477577, 9777541001475797001479757, 8877541001457887001478857, 9877541001457879001478759,
  8887541001488857001884587, 9987541001458997001475899, 9997541001457999001495979, 9888541001485889001584889,
  9988541001488959001489589, 9999541001495999001959949]

private theorem b145_5_ok : b145_5.all validRow = true := rfl

private def b145 : CheckedBlock :=
  ⟨b145_0 ++ b145_1 ++ b145_2 ++ b145_3 ++ b145_4 ++ b145_5, by simp only [List.all_append, b145_0_ok, b145_1_ok, b145_2_ok, b145_3_ok, b145_4_ok, b145_5_ok, Bool.and_self]⟩

private def b146_0 : List ℕ := [
  666641000664661000666461, 866641000468661000846661, 966641000146669000466619, 776641000146677000146767,
  876641000148667000166487, 986641000148669000166849, 996641000166949000169649, 777641000146777000167747,
  977641000146977000147769, 887641000148867000184687, 987641000146987000147689, 888641000488861000848681]

private theorem b146_0_ok : b146_0.all validRow = true := rfl

private def b146_1 : List ℕ := [
  998641000146989000149689, 999641000149969000164999, 6666641006466661006664661, 8666641004666681006468661,
  9666641001646669004666691, 7766641001466677001466767, 8766641001468667001664867, 9866641001466869001664869,
  9966641001496669001666499, 7776641001476677001647677, 9776641001466797001476967, 8876641001466887001486687]

private theorem b146_1_ok : b146_1.all validRow = true := rfl

private def b146_2 : List ℕ := [
  9876641001466897001468967, 8886641004686881004868861, 9986641001468969001486699, 9996641001466999001469969,
  8777641001467787001476877, 9777641001467779001469777, 8877641001467887001468877, 9977641001469977001476799,
  9887641001467889001468897, 9987641001467989001468799, 8888641004886881004888861, 9888641001468889001488869]

private theorem b146_2_ok : b146_2.all validRow = true := rfl

private def b146_3 : List ℕ := [
  9998641001486999001498969, 9999641001499699001699499]

private theorem b146_3_ok : b146_3.all validRow = true := rfl

private def b146 : CheckedBlock :=
  ⟨b146_0 ++ b146_1 ++ b146_2 ++ b146_3, by simp only [List.all_append, b146_0_ok, b146_1_ok, b146_2_ok, b146_3_ok, Bool.and_self]⟩

private def b147_0 : List ℕ := [
  877741000147787000174877, 977741000147779000147977, 887741000178487000418787, 997741000147799000147997,
  988741000178489000184879, 998741000148997000174989, 7777741001774777004717777, 8777741001477787001478777,
  9877741001477789001477897, 9977741001477979001747799, 8887741001478887001487887, 9887741001478987001479887]

private theorem b147_0_ok : b147_0.all validRow = true := rfl

private def b147_1 : List ℕ := [
  9997741001477999001479997, 8888741001884887001888487, 9988741001487989001498789, 9998741001478999001489799]

private theorem b147_1_ok : b147_1.all validRow = true := rfl

private def b147 : CheckedBlock :=
  ⟨b147_0 ++ b147_1, by simp only [List.all_append, b147_0_ok, b147_1_ok, Bool.and_self]⟩

private def b148_0 : List ℕ := [
  888841000884881008048881, 988841000418889000488981, 999841000149899000184999, 9888841001884889001888849,
  9988841001488989001489889, 9999841001899949001989499]

private theorem b148_0_ok : b148_0.all validRow = true := rfl

private def b148 : CheckedBlock := ⟨b148_0, b148_0_ok⟩

private def b149_0 : List ℕ := [
  999941000199499000419999, 9999941001949999001999499]

private theorem b149_0_ok : b149_0.all validRow = true := rfl

private def b149 : CheckedBlock := ⟨b149_0, b149_0_ok⟩

private def b155_0 : List ℕ := [
  555551005055551005505551, 755551000155557000551557, 855551000585551005055581, 665551000555661000556651,
  765551000155657000555167, 965551000155569000165559, 875551000185557000515587, 975551000155579000157559,
  885551000585581000855581, 995551000155599000551959, 666551000565661000656561, 866551000556861000558661]

private theorem b155_0_ok : b155_0.all validRow = true := rfl

private def b155_1 : List ℕ := [
  966551000156659000165569, 776551000156577000176557, 876551000158567000158657, 986551000155689000156589,
  996551000155699000159569, 777551000155777000175757, 977551000155797000157579, 887551000155887000515887,
  987551000158597000158759, 888551000558881000585881, 998551000158959000159589, 999551000195599000199559]

private theorem b155_1_ok : b155_1.all validRow = true := rfl

private def b155_2 : List ℕ := [
  5555551550550551550555051, 6555551005565551056505551, 8555551005558551080555551, 9555551005555591009555551,
  7655551001555657001655557, 8655551005555681005555861, 7755551001575557005157557, 9755551001555579001555759,
  8855551005588551005855581, 9855551001558559001585559, 6665551006556651006565561, 7665551001556567001556657]

private theorem b155_2_ok : b155_2.all validRow = true := rfl

private def b155_3 : List ℕ := [
  9665551001565569001565659, 8765551001556587001585657, 9765551001555679001556759, 8865551005568581005568851,
  9965551001555699001555969, 7775551001575757001755757, 8775551001555787001558757, 9875551001558597001558759,
  9975551001555997001559759, 8885551005858581008555881, 9885551001585589001855589, 9995551001555999001955959]

private theorem b155_3_ok : b155_3.all validRow = true := rfl

private def b155_4 : List ℕ := [
  6666551005566661005665661, 8666551005566681005685661, 9666551001556669001566659, 7766551001556767001557667,
  8766551001565867001566857, 9866551001556869001565869, 9966551001559669001565969, 7776551001575677001575767,
  9776551001556977001557769, 8876551001558867001585687, 9876551001556897001557869, 8886551005586881005588861]

private theorem b155_4_ok : b155_4.all validRow = true := rfl

private def b155_5 : List ℕ := [
  9986551001559689001568599, 9996551001559969001569599, 8777551001587577001755877, 9777551001557797001559777,
  8877551001558787001558877, 9977551001559797001577599, 9887551001557889001558789, 9987551001558979001559879,
  8888551005885881008558881, 9888551001585889001588859, 9998551001559989001855999, 9999551001959599001999559]

private theorem b155_5_ok : b155_5.all validRow = true := rfl

private def b155 : CheckedBlock :=
  ⟨b155_0 ++ b155_1 ++ b155_2 ++ b155_3 ++ b155_4 ++ b155_5, by simp only [List.all_append, b155_0_ok, b155_1_ok, b155_2_ok, b155_3_ok, b155_4_ok, b155_5_ok, Bool.and_self]⟩

private def b156_0 : List ℕ := [
  766651000165667000166567, 866651000566681000656681, 776651000156677000157667, 976651000156679000156967,
  886651000658681000668581, 986651000186569000516689, 877651000157867000165877, 977651000156797000157679,
  887651000156887000158867, 997651000156799000156979, 988651000185869000186859, 998651000156899000158699]

private theorem b156_0_ok : b156_0.all validRow = true := rfl

private def b156_1 : List ℕ := [
  7666651001666657005676661, 8666651005666681005866661, 7766651001566767001567667, 9766651001566769001576669,
  8866651005668681005686861, 9866651001656689001656869, 8776651001568767001656877, 9776651001566779001567679,
  8876651001568687001568867, 9976651001566997001596697, 9886651001566889001586869, 9986651001568969001586699]

private theorem b156_1_ok : b156_1.all validRow = true := rfl

private def b156_2 : List ℕ := [
  7777651001576777001577767, 8777651001586777001675787, 9877651001567789001567987, 9977651001569977001576997,
  8887651001586887001588687, 9887651001576889001586789, 9997651001567999001579969, 8888651008588681008868581,
  9988651001569889001586989, 9998651001589969001596989]

private theorem b156_2_ok : b156_2.all validRow = true := rfl

private def b156 : CheckedBlock :=
  ⟨b156_0 ++ b156_1 ++ b156_2, by simp only [List.all_append, b156_0_ok, b156_1_ok, b156_2_ok, Bool.and_self]⟩

private def b157_0 : List ℕ := [
  777751000571777000577177, 877751000157877000158777, 987751000157897000159787, 997751000157799000159779,
  888751000188857000578881, 988751000157889000178859, 999751000157999000159799, 7777751001775777005777771,
  9777751001597777001757779, 8877751001578877001587787, 9877751001577879001577897, 8887751001588877001857887]

private theorem b157_0_ok : b157_0.all validRow = true := rfl

private def b157_1 : List ℕ := [
  9987751001578979001587799, 9997751001577999001579979, 9888751001588879001588987, 9988751001579889001587899,
  9999751001799599001957999]

private theorem b157_1_ok : b157_1.all validRow = true := rfl

private def b157 : CheckedBlock :=
  ⟨b157_0 ++ b157_1, by simp only [List.all_append, b157_0_ok, b157_1_ok, Bool.and_self]⟩

private def b158_0 : List ℕ := [
  888851000588881000885881, 998851000189859000198589, 999851000159899000189599, 8888851005888881008858881,
  9888851001588889001858889, 9998851001589899001598899, 9999851001598999001859999]

private theorem b158_0_ok : b158_0.all validRow = true := rfl

private def b158 : CheckedBlock := ⟨b158_0, b158_0_ok⟩

private def b166_0 : List ℕ := [
  666661006066661006666061, 766661000166667000666167, 966661000166669000616669, 876661000166867000666187,
  976661000166679000166967, 886661000688661006066881, 996661000619669000696691, 777661000167677000176677,
  877661000168677000616787, 987661000166987000168697, 997661000166799000166979, 888661000688861000888661]

private theorem b166_0_ok : b166_0.all validRow = true := rfl

private def b166_1 : List ℕ := [
  988661000168869000186689, 999661000196699000199669, 6666661066066661606066661, 7666661006616667006666167,
  9666661006166669006696661, 8766661001686667006168667, 9766661001966667006616697, 8866661006668861006686681,
  9966661001966669006196669, 7776661001676767001677667, 8776661001667867001676687, 9876661001666789001666897]

private theorem b166_1_ok : b166_1.all validRow = true := rfl

private def b166_2 : List ℕ := [
  9976661001667969001669697, 8886661006668881006868681, 9886661001668869001688669, 9996661001666999001696969,
  7777661001667777001767767, 9777661001667779001697677, 8877661001676887001678687, 9877661001667789001676879,
  8887661001868687001886867, 9987661001667899001669879, 9997661001669799001669979, 9888661001668889001886869]

private theorem b166_2_ok : b166_2.all validRow = true := rfl

private def b166_3 : List ℕ := [
  9988661001688969001689869, 9999661001669999001699969]

private theorem b166_3_ok : b166_3.all validRow = true := rfl

private def b166 : CheckedBlock :=
  ⟨b166_0 ++ b166_1 ++ b166_2 ++ b166_3, by simp only [List.all_append, b166_0_ok, b166_1_ok, b166_2_ok, b166_3_ok, Bool.and_self]⟩

private def b167_0 : List ℕ := [
  777761000167777000176777, 977761000167779000169777, 887761000167887000176887, 987761000167879000167987,
  888761000168887000188687, 998761000167899000169789, 999761000179969000196799, 8777761001677787001677877,
  9777761001677779001769777, 8877761001677887001678877, 9977761001677997001679779, 9887761001678879001688977]

private theorem b167_0_ok : b167_0.all validRow = true := rfl

private def b167_1 : List ℕ := [
  9987761001677899001678979, 8888761001688887001886887, 9888761001678889001688789, 9998761001687999001697989,
  9999761001699799001799969]

private theorem b167_1_ok : b167_1.all validRow = true := rfl

private def b167 : CheckedBlock :=
  ⟨b167_0 ++ b167_1, by simp only [List.all_append, b167_0_ok, b167_1_ok, Bool.and_self]⟩

private def b168_0 : List ℕ := [
  988861000186889000188869, 998861000168899000169889, 8888861008888861088088681, 9988861001868989001889689,
  9998861001886999001889969]

private theorem b168_0_ok : b168_0.all validRow = true := rfl

private def b168 : CheckedBlock := ⟨b168_0, b168_0_ok⟩

private def b169_0 : List ℕ := [
  999961000619999000916999, 9999961001999969009169999]

private theorem b169_0_ok : b169_0.all validRow = true := rfl

private def b169 : CheckedBlock := ⟨b169_0, b169_0_ok⟩

private def b177_0 : List ℕ := [
  877771000177787000771877, 977771000177797000717797, 887771000177887000178877, 997771000177979000179779,
  988771000177889000178897, 998771000178799000179897, 7777771077777107077077177, 8777771007187777007771787,
  9877771001777879001778977, 9977771001777799001779779, 8887771001887877007188787, 9887771001778879001789787]

private theorem b177_0_ok : b177_0.all validRow = true := rfl

private def b177_1 : List ℕ := [
  9997771001799797001977979, 8888771001878887007818887, 9988771001778899001779889, 9998771001789979001798997]

private theorem b177_1_ok : b177_1.all validRow = true := rfl

private def b177 : CheckedBlock :=
  ⟨b177_0 ++ b177_1, by simp only [List.all_append, b177_0_ok, b177_1_ok, Bool.and_self]⟩

private def b178_0 : List ℕ := [
  888871000818887000888781, 988871000178889000189887, 999871000179899000179989, 9888871001878889001888879,
  9988871001888979001987889, 9999871001789999001798999]

private theorem b178_0_ok : b178_0.all validRow = true := rfl

private def b178 : CheckedBlock := ⟨b178_0, b178_0_ok⟩

private def b179_0 : List ℕ := [
  999971000179999000199799, 9999971001799999001997999]

private theorem b179_0_ok : b179_0.all validRow = true := rfl

private def b179 : CheckedBlock := ⟨b179_0, b179_0_ok⟩

private def b188_0 : List ℕ := [
  888881008088881008888801, 998881000881899000888919, 999881000188999000189989, 8888881080888881088880881,
  9888881009888881090888881, 9998881008189899008891899, 9999881001889999001988999]

private theorem b188_0_ok : b188_0.all validRow = true := rfl

private def b188 : CheckedBlock := ⟨b188_0, b188_0_ok⟩

private def b199_0 : List ℕ := [
  999991000199999000991999, 9999991009999991099909991]

private theorem b199_0_ok : b199_0.all validRow = true := rfl

private def b199 : CheckedBlock := ⟨b199_0, b199_0_ok⟩

private def b222_0 : List ℕ := [
  322222002222023002222203, 722222020202227022020227, 922222020022229020202229, 332222000222323002022233,
  532222000225223000252223, 632222002022263002026223, 832222000222823000228223, 932222000222293000222329,
  742222000222247000242227, 752222000222527000225227, 952222000522229002220529, 962222000222269002026229]

private theorem b222_0_ok : b222_0.all validRow = true := rfl

private def b222_1 : List ℕ := [
  772222000272227002027227, 872222002028227002202287, 982222000222289000282229, 992222002092229002202929,
  433222000223243000223423, 533222000222533000223253, 733222000222337000223273, 833222000223283000223823,
  443222000224423000242243, 643222000222643000246223, 743222000222347000222437, 943222000222349000222493]

private theorem b222_1_ok : b222_1.all validRow = true := rfl

private def b222_2 : List ℕ := [
  553222000222553000225523, 653222000225263000262253, 853222000228523000252283, 953222000222953000223259,
  763222000222367000262237, 863222000222863000226283, 773222000222773000223277, 973222000222379000222793,
  883222000222883000822823, 983222000222389000222839, 944222000224429000422249, 754222000224527000225427]

private theorem b222_2_ok : b222_2.all validRow = true := rfl

private def b222_3 : List ℕ := [
  764222000222647000224267, 964222000224629000242629, 874222000228427000282427, 974222000222947000224729,
  994222000222499000224299, 755222000222557000225257, 955222000225529000522259, 965222000222659000225629,
  775222000227257000252277, 875222000222587000222857, 985222000225289000225829, 995222000225299000229529]

private theorem b222_3_ok : b222_3.all validRow = true := rfl

private def b222_4 : List ℕ := [
  766222000226267000262627, 776222000227267000227627, 976222000222679000222967, 986222000682229000862229,
  877222000222787000222877, 977222000222779000222977, 887222000282287000282827, 997222000222799000222979,
  988222000228829002228089, 998222000228299000228929, 7222222020222227022022227, 3322222003222223030222223]

private theorem b222_4_ok : b222_4.all validRow = true := rfl

private def b222_5 : List ℕ := [
  4322222002222243002422223, 6322222002222263002262223, 7322222002222273002222327, 9322222002222239002222293,
  9422222002222249002422229, 7522222002222527002522227, 7622222002226227062202227, 9622222002222629002226229,
  8722222002222287082220227, 9722222002222729090222227, 9922222002222929002922229, 3332222002222333002223233]

private theorem b222_5_ok : b222_5.all validRow = true := rfl

private def b222_6 : List ℕ := [
  5332222002222533002223253, 6332222002223623002262233, 8332222002222383002223283, 9332222002222933002223329,
  4432222002222443002422243, 5432222002222543002245223, 7432222002232427002234227, 8432222002224283002228243,
  6532222002222653002225263, 7532222002222537002222573, 9532222002222593002223259, 6632222002222663002266223]

private theorem b222_6_ok : b222_6.all validRow = true := rfl

private def b222_7 : List ℕ := [
  8632222002222683002226283, 9632222002223269002226293, 7732222002222377002227273, 8732222002222387002222783,
  9832222002222839002222893, 9932222002229239002232929, 7442222002224247002244227, 9442222002224429004224229,
  9542222002224259002225429, 7642222002224267002224627, 7742222002222477002242277, 9742222002224279002227429]

private theorem b222_7_ok : b222_7.all validRow = true := rfl

private def b222_8 : List ℕ := [
  9842222002224289002282249, 7552222002522257002525227, 7652222002222567002225627, 9652222002222659002225269,
  8752222002258227002282257, 9752222002222579002227259, 9952222002222599002292259, 9662222002262269002262629,
  7762222002227627002262727, 8762222002222687002282627, 9862222002268229002628229, 9962222006222299006922229]

private theorem b222_8_ok : b222_8.all validRow = true := rfl

private def b222_9 : List ℕ := [
  7772222002227727002272727, 9772222002222977002229277, 8872222002882227008282227, 9872222002228927002278229,
  9982222002228299002292289, 9992222002229299002292299, 4333222002233243002234233, 5333222002232353002233523,
  7333222002227333002232337, 8333222002223383002223833, 4433222002223443002242343, 6433222002224633002232463]

private theorem b222_9_ok : b222_9.all validRow = true := rfl

private def b222_10 : List ℕ := [
  7433222002223743002224337, 9433222002223493002223943, 5533222002225533002252353, 6533222002223563002226353,
  8533222002223853002225833, 9533222002225339002225393, 7633222002223673002226373, 8633222002226383002236823,
  7733222002223773002232773, 9733222002223937002223973, 8833222002223883002228383, 9833222002223839002223983]

private theorem b222_10_ok : b222_10.all validRow = true := rfl

private def b222_11 : List ℕ := [
  5443222002254243002422543, 6443222002244623002262443, 8443222002242843002244283, 9443222002223449002224493,
  5543222002224553002225543, 7543222002223457002224753, 8543222002228543002254283, 6643222002226463002242663,
  7643222002223467002224367, 9643222002223469002226493, 8743222002224837002227843, 9743222002223497002224379]

private theorem b222_11_ok : b222_11.all validRow = true := rfl

private def b222_12 : List ℕ := [
  8843222002228483002242883, 9943222002223499002224939, 6553222002225563002225653, 7553222002225753002235257,
  9553222002225593002252359, 6653222002256623002262563, 8653222002225683002225863, 9653222002226593002226953,
  7753222002223757002237527, 8753222002223587002223857, 9853222002225389002229853, 9953222002232959002252399]

private theorem b222_12_ok : b222_12.all validRow = true := rfl

private def b222_13 : List ℕ := [
  7663222002226673002236627, 8663222002228663002266283, 7763222002223677002227367, 9763222002223679002223967,
  8863222002288263002628823, 9863222002223869002226839, 8773222002238277002273827, 9773222002227397002227739,
  8873222002228783002232887, 9973222002227399002229379, 9883222002228893002228983, 9983222002228939002229389]

private theorem b222_13_ok : b222_13.all validRow = true := rfl

private def b222_14 : List ℕ := [
  7444222002224447002244427, 7544222002224457002244257, 9544222002224459002242549, 9644222002242469002244269,
  7744222002274247002422477, 8744222002242847002244287, 9844222002224489002228449, 9944222002242949002244929,
  9554222002224559002255249, 7654222002224567002224657, 7754222002224757002225747, 9754222002224597002225749]

private theorem b222_14_ok : b222_14.all validRow = true := rfl

private def b222_15 : List ℕ := [
  9854222002228549002245289, 7664222002224667002226467, 9664222002224669002246269, 8764222002224687002224867,
  9764222002224679002226479, 9964222002224969002262499, 7774222002227747002242777, 8774222002228747002274287,
  9874222002224879002224897, 9974222002224979002227499, 9884222002282849002288249, 9994222002292949002299249]

private theorem b222_15_ok : b222_15.all validRow = true := rfl

private def b222_16 : List ℕ := [
  7555222002225557002252557, 7655222002225567002226557, 9655222002225569002225659, 8755222002252587002258527,
  9755222002225579002257529, 9955222002225599002225959, 9665222002226569002226659, 7765222002227657002265727,
  8765222002228657002252867, 9865222002225689002226859, 9965222002225969002229569, 7775222002225777002272757]

private theorem b222_16_ok : b222_16.all validRow = true := rfl

private def b222_17 : List ℕ := [
  9775222002227597002252779, 8875222002225887002258287, 9875222002225879002227859, 9985222002228959002229589,
  9995222002225999002229599, 7666222002266267002666227, 7766222002226767002272667, 9766222002226769002227669,
  9866222002266289002266829, 8776222002226787002262877, 9776222002229767002262977, 8876222002228687002228867]

private theorem b222_17_ok : b222_17.all validRow = true := rfl

private def b222_18 : List ℕ := [
  9976222002229697002229769, 9886222002262889002268289, 9986222002226899002226989, 7777222002227777002277727,
  8777222002228777002277287, 9877222002227789002228797, 9977222002229779002272997, 8887222002288287008222887,
  9887222002227889002228987, 9997222002722999002792299, 9988222002229889002282899, 9998222002289929002892299]

private theorem b222_18_ok : b222_18.all validRow = true := rfl

private def b222 : CheckedBlock :=
  ⟨b222_0 ++ b222_1 ++ b222_2 ++ b222_3 ++ b222_4 ++ b222_5 ++ b222_6 ++ b222_7 ++ b222_8 ++ b222_9 ++ b222_10 ++ b222_11 ++ b222_12 ++ b222_13 ++ b222_14 ++ b222_15 ++ b222_16 ++ b222_17 ++ b222_18, by simp only [List.all_append, b222_0_ok, b222_1_ok, b222_2_ok, b222_3_ok, b222_4_ok, b222_5_ok, b222_6_ok, b222_7_ok, b222_8_ok, b222_9_ok, b222_10_ok, b222_11_ok, b222_12_ok, b222_13_ok, b222_14_ok, b222_15_ok, b222_16_ok, b222_17_ok, b222_18_ok, Bool.and_self]⟩

private def b223_0 : List ℕ := [
  333322000232333000233323, 433322000232433000233423, 633322000223633000232363, 733322000223337000233327,
  933322000223339000233239, 543322000223543000225343, 643322000223463000224363, 843322000223843000238423,
  943322000223439000223493, 553322000225353000235523, 753322000223753000225373, 853322000225383000228353]

private theorem b223_0_ok : b223_0.all validRow = true := rfl

private def b223_1 : List ℕ := [
  663322000232663000623263, 763322000223367000223637, 963322000223963000232963, 873322000223837000228337,
  973322000227393000229373, 883322000228383000282383, 993322000223939000229393, 444322000224443000244243,
  544322000242453000244253, 744322000224473000224743, 844322000228443000242483, 654322000224563000226453]

private theorem b223_1_ok : b223_1.all validRow = true := rfl

private def b223_2 : List ℕ := [
  754322000223547000225347, 954322000223549000224359, 664322000226463000226643, 864322000224683000224863,
  964322000223469000226943, 774322000223747000224737, 874322000232487000232847, 984322000223849000243829,
  994322000224993000232499, 555322000255253000255523, 655322000226553000262553, 855322000225583000252583]

private theorem b223_2_ok : b223_2.all validRow = true := rfl

private def b223_3 : List ℕ := [
  955322000229553000252359, 765322000225637000226357, 865322000225683000258623, 775322000223577000223757,
  975322000223759000227593, 885322000228853000258283, 985322000223589000225839, 666322000226663000622663,
  766322000223667000226367, 966322000232669000262369, 876322000226783000228637, 976322000223679000223697]

private theorem b223_3_ok : b223_3.all validRow = true := rfl

private def b223_4 : List ℕ := [
  886322000262883000268283, 996322000223969000229639, 777322000227377000232777, 877322000227387000227873,
  987322000227893000228793, 997322000227399000227993, 888322000228883000288283, 988322000228983000238829,
  999322000223999000229399, 3333322002332333002333323, 4333322002233433002243333, 6333322002363233002623333]

private theorem b223_4_ok : b223_4.all validRow = true := rfl

private def b223_5 : List ℕ := [
  7333322002233337002233373, 9333322002239333002332339, 5433322002245333002324353, 6433322002263433002323463,
  8433322002233843002234833, 9433322002234339002243393, 5533322002235353002253353, 7533322002233537002233573,
  8533322002235383002253833, 6633322002236363002263633, 7633322002236373002236733, 9633322002293633002323369]

private theorem b223_5_ok : b223_5.all validRow = true := rfl

private def b223_6 : List ℕ := [
  8733322002273833002283733, 9733322002233379002233397, 8833322002283833002338283, 9933322002233939002233993,
  4443322002342443002434423, 5443322002234543002243453, 7443322002234437002243743, 8443322002234483002283443,
  6543322002234563002256343, 7543322002233547002235437, 9543322002233459002234539, 6643322002243663002246633]

private theorem b223_6_ok : b223_6.all validRow = true := rfl

private def b223_7 : List ℕ := [
  8643322002234863002236483, 9643322002234693002236349, 7743322002233747002237743, 8743322002238347002238473,
  9843322002233489002234983, 9943322002233499002234993, 5553322002235553002355253, 6553322002253653002256533,
  8553322002255833002352583, 9553322002235539002253539, 7653322002233657002235637, 8653322002235683002236583]

private theorem b223_7_ok : b223_7.all validRow = true := rfl

private def b223_8 : List ℕ := [
  7753322002233757002235377, 9753322002233597002235973, 8853322002283583002358283, 9853322002233859002238359,
  6663322002266633002326663, 7663322002263763002266337, 9663322002236369002236693, 8763322002233867002236873,
  9763322002236397002237369, 8863322002286833002288633, 9963322002233969002239639, 7773322002237773002277733]

private theorem b223_8_ok : b223_8.all validRow = true := rfl

private def b223_9 : List ℕ := [
  8773322002233787002233877, 9873322002233879002238937, 9973322002237399002239793, 8883322002288833002328883,
  9883322002239883002283839, 9993322002233999002299933, 4444322004224443004244423, 6444322002264443002426443,
  7444322002234447002324447, 9444322002244439002424349, 5544322002244553002245543, 6544322002244563002244653]

private theorem b223_9_ok : b223_9.all validRow = true := rfl

private def b223_10 : List ℕ := [
  8544322002245483002285443, 9544322002234549002244953, 7644322002243467002244367, 8644322002244863002246483,
  7744322002237447002243477, 9744322002243497002244937, 8844322002244883002842843, 9844322002234849002248349,
  5554322002455253002524553, 7554322002235547002245357, 8554322002245583002254853, 6654322002265463002265643]

private theorem b223_10_ok : b223_10.all validRow = true := rfl

private def b223_11 : List ℕ := [
  7654322002235647002236457, 9654322002235469002246359, 8754322002234587002235847, 9754322002234579002234597,
  8854322002248583002248853, 9954322002234959002235949, 6664322002266463002466263, 8664322002246683002246863,
  9664322002243669002266493, 7764322002234677002236477, 8764322002238647002248637, 9864322002236489002248639]

private theorem b223_11_ok : b223_11.all validRow = true := rfl

private def b223_12 : List ℕ := [
  9964322002234699002236499, 7774322002237747002243777, 9774322002234797002237479, 8874322002238487002243887,
  9874322002234789002238749, 8884322002288843002428883, 9984322002234899002249983, 9994322002239949002249399,
  6555322002526553002552653, 7555322002235557002253557, 9555322002325559002532559, 6655322002255663002526653]

private theorem b223_12_ok : b223_12.all validRow = true := rfl

private def b223_13 : List ℕ := [
  8655322002258653002285653, 9655322002253659002255639, 7755322002277553002352577, 8755322002235587002238557,
  9855322002235859002258539, 9955322002235599002253599, 7665322002236657002256367, 8665322002528663002568263,
  7765322002235677002235767, 9765322002256379002256739, 8865322002258863002268853, 9865322002235869002238569]

private theorem b223_13_ok : b223_13.all validRow = true := rfl

private def b223_14 : List ℕ := [
  8775322002238757002257837, 9775322002235797002237957, 8875322002235887002253887, 9975322002235997002239759,
  9885322002238589002285389, 9985322002238959002253899, 6666322006226663006622663, 7666322002236667002266637,
  9666322002266639002326669, 8766322002263687002266783, 9766322002236697002236769, 8866322002266883002268863]

private theorem b223_14_ok : b223_14.all validRow = true := rfl

private def b223_15 : List ℕ := [
  9966322002263699002263969, 7776322002263777002267737, 8776322002238767002263787, 9876322002236879002236987,
  9976322002267399002269739, 8886322002286883002826883, 9886322002268389002268839, 9996322002236999002296939,
  7777322002277377002327777, 9777322002279773002293777, 8877322002238787002277883, 9877322002237789002238779]

private theorem b223_15_ok : b223_15.all validRow = true := rfl

private def b223_16 : List ℕ := [
  8887322002283887002728883, 9987322002237899002238799, 9997322002239997002279993, 9888322002283889002288893,
  9988322002238989002239889, 9999322002299939002929939]

private theorem b223_16_ok : b223_16.all validRow = true := rfl

private def b223 : CheckedBlock :=
  ⟨b223_0 ++ b223_1 ++ b223_2 ++ b223_3 ++ b223_4 ++ b223_5 ++ b223_6 ++ b223_7 ++ b223_8 ++ b223_9 ++ b223_10 ++ b223_11 ++ b223_12 ++ b223_13 ++ b223_14 ++ b223_15 ++ b223_16, by simp only [List.all_append, b223_0_ok, b223_1_ok, b223_2_ok, b223_3_ok, b223_4_ok, b223_5_ok, b223_6_ok, b223_7_ok, b223_8_ok, b223_9_ok, b223_10_ok, b223_11_ok, b223_12_ok, b223_13_ok, b223_14_ok, b223_15_ok, b223_16_ok, Bool.and_self]⟩

private def b224_0 : List ℕ := [
  744422000242447000244247, 944422000224449000242449, 954422000244529000252449, 764422000224467000242467,
  774422000242747000424727, 974422000224947000242479, 984422000284429000424829, 755422000225457000245257,
  765422000226547000245627, 965422000224569000226549, 875422000228457000248257, 975422000224579000224759]

private theorem b224_0_ok : b224_0.all validRow = true := rfl

private def b224_1 : List ℕ := [
  995422000225499000225949, 966422000224669000226649, 776422000224677000227467, 876422000226487000228647,
  986422000224869000228469, 996422000224699000224969, 777422000272477000274277, 977422000224797000224977,
  887422000228847000242887, 987422000224897000227489, 998422000229849000242989, 999422000229499000229949]

private theorem b224_1_ok : b224_1.all validRow = true := rfl

private def b224_2 : List ℕ := [
  9444422004242449004424249, 7544422002424547002425447, 7644422002446247002644247, 9644422002424649002642449,
  8744422002248447002442487, 9744422002244479002247449, 9944422002244499002294449, 7554422002245457002254457,
  9554422002244559002245459, 9654422002244659002254649, 7754422002244577002254477, 8754422002244587002258447]

private theorem b224_2_ok : b224_2.all validRow = true := rfl

private def b224_3 : List ℕ := [
  9854422002244589002244859, 9954422002259449002424599, 7664422002244667002246467, 7764422002247467002424767,
  9764422002244769002246749, 9864422002244689002248469, 8774422002244787002274487, 9774422002244779002249477,
  8874422002248847002284487, 9974422002247499002274949, 9884422002248489002248849, 9984422002244899002284949]

private theorem b224_3_ok : b224_3.all validRow = true := rfl

private def b224_4 : List ℕ := [
  9555422002255459002255549, 7655422002245657002246557, 7755422002245577002254757, 9755422002245597002245759,
  9855422002254589002255489, 7665422002256467002264567, 9665422002256469002264569, 8765422002245687002248567,
  9765422002245679002247569, 9965422002254969002264599, 7775422002247577002275477, 8775422002245787002247857]

private theorem b224_4_ok : b224_4.all validRow = true := rfl

private def b224_5 : List ℕ := [
  9875422002248759002254789, 9975422002245799002245979, 9885422002245889002284589, 9995422002249959002259949,
  9666422002266469002626649, 7766422002246767002266477, 8766422002246687002268647, 9866422002246689002246869,
  9966422002246969002264699, 7776422002264777002277647, 9776422002246977002247697, 8876422002248867002284687]

private theorem b224_5_ok : b224_5.all validRow = true := rfl

private def b224_6 : List ℕ := [
  9876422002246789002248679, 9986422002248699002248969, 9996422002246999002249969, 8777422002277487002278477,
  9777422002247797002247977, 8877422002247887002248787, 9977422002279749002294797, 9887422002284879002288479,
  9987422002247899002249987, 9888422002288849002428889, 9998422002248999002298949, 9999422002299499002299949]

private theorem b224_6_ok : b224_6.all validRow = true := rfl

private def b224 : CheckedBlock :=
  ⟨b224_0 ++ b224_1 ++ b224_2 ++ b224_3 ++ b224_4 ++ b224_5 ++ b224_6, by simp only [List.all_append, b224_0_ok, b224_1_ok, b224_2_ok, b224_3_ok, b224_4_ok, b224_5_ok, b224_6_ok, Bool.and_self]⟩

private def b225_0 : List ℕ := [
  755522000525257000552527, 955522000252559000255259, 965522000225569000522569, 775522000522757000525727,
  875522000258527000522857, 985522000225859000228559, 995522000295259000522959, 766522000226657000252667,
  776522000225767000227567, 976522000225697000225769, 986522000225689000252869, 877522000228577000228757]

private theorem b225_0_ok : b225_0.all validRow = true := rfl

private def b225_1 : List ℕ := [
  977522000225779000225977, 887522000228587000252887, 997522000229759000252979, 988522000225889000228859,
  998522000225989000228959, 7555522002525557005255527, 7655522002255567002255657, 9655522002255569002256559,
  8755522002528557002552587, 9755522002257559002259557, 9955522002255959002525599, 9665522002525669002566259]

private theorem b225_1_ok : b225_1.all validRow = true := rfl

private def b225_2 : List ℕ := [
  7765522002255677002255767, 8765522002255867002256857, 9865522002265589002285659, 9965522002255969002256959,
  7775522002257757002527757, 9775522002255797002257579, 8875522002255887002285587, 9875522002255987002257859,
  9985522002255899002255989, 9995522002255999002529959, 7666522002562667002626567, 7766522002256677002257667]

private theorem b225_2_ok : b225_2.all validRow = true := rfl

private def b225_3 : List ℕ := [
  9766522002256697002526697, 9866522002256689002265869, 8776522002257687002257867, 9776522002265779002265797,
  8876522002256887002268587, 9976522002259769002259967, 9886522002268589002285869, 9986522002258969002265899,
  7777522002572777002727577, 8777522002257877002277857, 9877522002257987002258779, 9977522002257799002279759]

private theorem b225_3_ok : b225_3.all validRow = true := rfl

private def b225_4 : List ℕ := [
  8887522002588827002828857, 9887522002258987002288597, 9997522002529799002529997, 9988522002259889002298589,
  9998522002295989002298599]

private theorem b225_4_ok : b225_4.all validRow = true := rfl

private def b225 : CheckedBlock :=
  ⟨b225_0 ++ b225_1 ++ b225_2 ++ b225_3 ++ b225_4, by simp only [List.all_append, b225_0_ok, b225_1_ok, b225_2_ok, b225_3_ok, b225_4_ok, Bool.and_self]⟩

private def b226_0 : List ℕ := [
  766622000626627000662267, 966622000226669000266269, 876622000268267000628267, 976622000226697000226769,
  996622000296269000626929, 777622000226777000267277, 877622000228677000262877, 987622000226789000227869,
  997622000226799000227699, 988622000228869000282869, 999622000229699000292969, 7666622002666267006626267]

private theorem b226_0_ok : b226_0.all validRow = true := rfl

private def b226_1 : List ℕ := [
  9666622002662669006266269, 8766622002628667002686267, 9766622002266679002266697, 9966622002626699002626969,
  7776622002266777002267677, 8776622002266787002268677, 9876622002266897002269867, 9976622002269769002276699,
  9886622002268869002668829, 9996622002269699002296699, 7777622002277767002677277, 9777622002267977002269777]

private theorem b226_1_ok : b226_1.all validRow = true := rfl

private def b226_2 : List ℕ := [
  8877622002286787002286877, 9877622002267879002268779, 8887622002268887002288687, 9987622002268979002268997,
  9997622002276999002296979, 9888622002628889002828869, 9988622002269889002286989, 9999622002296999002692999]

private theorem b226_2_ok : b226_2.all validRow = true := rfl

private def b226 : CheckedBlock :=
  ⟨b226_0 ++ b226_1 ++ b226_2, by simp only [List.all_append, b226_0_ok, b226_1_ok, b226_2_ok, Bool.and_self]⟩

private def b227_0 : List ℕ := [
  777722000272777002270777, 977722000227797000227977, 887722000272887000278827, 987722000227789000228797,
  888722000228887002082887, 998722000227989000228799, 999722000229799000229979, 8777722002287777002728777,
  9777722002277797002297777, 8877722002278877002728877, 9977722002297797002727979, 9887722002277889002297887]

private theorem b227_0_ok : b227_0.all validRow = true := rfl

private def b227_1 : List ℕ := [
  9987722002278979002279897, 8888722002288887002828887, 9888722002288879002298887, 9998722002279899002289979,
  9999722002799299002979299]

private theorem b227_1_ok : b227_1.all validRow = true := rfl

private def b227 : CheckedBlock :=
  ⟨b227_0 ++ b227_1, by simp only [List.all_append, b227_0_ok, b227_1_ok, Bool.and_self]⟩

private def b228_0 : List ℕ := [
  988822000282889000822889, 998822000228989000288929, 9988822002298889002828989, 9998822002828999002829899]

private theorem b228_0_ok : b228_0.all validRow = true := rfl

private def b228 : CheckedBlock := ⟨b228_0, b228_0_ok⟩

private def b229_0 : List ℕ := [
  999922002092999002099299, 9999922002992999002999299]

private theorem b229_0_ok : b229_0.all validRow = true := rfl

private def b229 : CheckedBlock := ⟨b229_0, b229_0_ok⟩

private def b233_0 : List ℕ := [
  333332000323333000333233, 533332000233353000325333, 633332000236333000333623, 833332000323383000328333,
  933332000239333000323339, 443332000234343000243343, 543332000243533000253343, 743332000233347000233437,
  843332000234383000234833, 653332000253633000263533, 753332000233357000235337, 953332000295333000323359]

private theorem b233_0_ok : b233_0.all validRow = true := rfl

private def b233_1 : List ℕ := [
  663332000233663000266333, 863332000233683000238363, 963332000233693000236339, 773332000237373000237733,
  873332000233837000238373, 983332000233983000238339, 993332000233939000233993, 444332000344243000344423,
  644332000234463000243643, 744332000234473000234743, 944332000244339000244393, 554332000243553000245533]

private theorem b233_1_ok : b233_1.all validRow = true := rfl

private def b233_2 : List ℕ := [
  654332000234653000264353, 854332000235483000243583, 954332000233549000234539, 764332000234673000243367,
  864332000234683000234863, 774332000233477000233747, 974332000239347000243973, 884332000284833000288433,
  984332000233489000234893, 555332000235553000253553, 755332000233557000235537, 855332000253853000255383]

private theorem b233_2_ok : b233_2.all validRow = true := rfl

private def b233_3 : List ℕ := [
  665332000235663000236563, 765332000235673000236573, 965332000235369000253369, 875332000235783000238573,
  975332000233759000235397, 885332000238853000283583, 995332000233599000239539, 666332000266633000326663,
  866332000263863000286633, 966332000233669000263369, 776332000236377000236737, 876332000233687000236387]

private theorem b233_3_ok : b233_3.all validRow = true := rfl

private def b233_4 : List ℕ := [
  986332000233689000236893, 996332000233969000236399, 777332000233777000237737, 977332000237379000237973,
  887332000237883000238837, 987332000233879000238397, 888332000238883000288383, 998332000238939000239389,
  999332000293399000299393, 3333332003233333003333233, 5333332002333533003233533, 6333332002336333002633333]

private theorem b233_4_ok : b233_4.all validRow = true := rfl

private def b233_5 : List ℕ := [
  8333332002383333002833333, 9333332002339333003233339, 4433332002343343002344333, 5433332002335433002343533,
  7433332002333347002333473, 8433332002333483002343833, 6533332002335363002336353, 7533332002335733002373533,
  9533332002333593002333953, 6633332002333663003233663, 8633332003233683003233863, 9633332002333693002336393]

private theorem b233_5_ok : b233_5.all validRow = true := rfl

private def b233_6 : List ℕ := [
  7733332002333377002373337, 8733332002333783002333873, 9833332002333389002333839, 9933332002333399002333939,
  4443332002433443002434433, 6443332002334463002334643, 7443332002334743002343743, 9443332002334439002343349,
  5543332002343553002345533, 6543332002354633002363453, 8543332002334583002335843, 9543332002333459002333549]

private theorem b233_6_ok : b233_6.all validRow = true := rfl

private def b233_7 : List ℕ := [
  7643332002333467002333647, 8643332002334863002336843, 7743332002333477002334377, 9743332002333497002334793,
  8843332002343883002348383, 9843332002338493002343389, 5553332002355533002535353, 7553332002337553002355337,
  8553332002358353002538353, 6653332002356363002363563, 7653332002333657002335367, 9653332002335369002335639]

private theorem b233_7_ok : b233_7.all validRow = true := rfl

private def b233_8 : List ℕ := [
  8753332002333857002353387, 9753332002333579002333759, 8853332002835383002853833, 9953332002353399002353993,
  6663332002633663002636633, 8663332002336863002633863, 9663332002363639002366933, 7763332002333767002337367,
  8763332002333867002336783, 9863332002333689002333869, 9963332002336993002339369, 7773332002337737002337773]

private theorem b233_8_ok : b233_8.all validRow = true := rfl

private def b233_9 : List ℕ := [
  9773332002333797002337397, 8873332002333887002338783, 9873332002337389002337983, 8883332002338883002383883,
  9983332002339893002393389, 9993332002333999002399933, 5444332002345443002435443, 6444332002443643002444363,
  8444332002434483002434843, 9444332002343449002344439, 5544332002344553002345543, 7544332002334547002343547]

private theorem b233_9_ok : b233_9.all validRow = true := rfl

private def b233_10 : List ℕ := [
  8544332002345843002434583, 6644332002364643002366443, 7644332002336447002344673, 9644332002346349002349643,
  8744332002343487002344387, 9744332002334947002344379, 8844332002384483002384843, 9944332002334949002343949,
  6554332002354563002453653, 7554332002334557002335547, 9554332002335549002345593, 6654332002346653002354663]

private theorem b233_10_ok : b233_10.all validRow = true := rfl

private def b233_11 : List ℕ := [
  8654332002356843002358463, 9654332002335649002345963, 7754332002337547002345377, 8754332002343857002348573,
  9854332002335849002338549, 9954332002353499002359349, 7664332002343667002347663, 8664332002346863002366843,
  7764332002334767002343767, 9764332002334679002334769, 8864332002368843002463883, 9864332002336489002348693]

private theorem b233_11_ok : b233_11.all validRow = true := rfl

private def b233_12 : List ℕ := [
  8774332002338477002338747, 9774332002334779002337479, 8874332002347883002378483, 9974332002337949002343799,
  9884332002338489002338849, 9984332002334989002338949, 5555332002535553002555353, 6555332002356553002365553,
  8555332002355853002385553, 9555332002355359002355539, 7655332002336557002353657, 8655332002356583002385653]

private theorem b233_12_ok : b233_12.all validRow = true := rfl

private def b233_13 : List ℕ := [
  7755332002335577002353577, 9755332002353597002353759, 8855332002355883002358583, 9855332002338559002355389,
  6665332002356663002366653, 7665332002335667002356763, 9665332002336569002365639, 8765332002338657002353867,
  9765332002335679002335769, 8865332002356883002368853, 9965332002335969002339569, 7775332002357737002375773]

private theorem b233_13_ok : b233_13.all validRow = true := rfl

private def b233_14 : List ℕ := [
  8775332002335877002338757, 9875332002335789002337859, 9975332002335997002353979, 8885332002385883002388583,
  9885332002358893002385983, 9995332002359993002393959, 6666332002636663002666633, 8666332002386663002636863,
  9666332002366369002636369, 7766332002337667002373667, 8766332002338667002366387, 9866332002366389002368963]

private theorem b233_14_ok : b233_14.all validRow = true := rfl

private def b233_15 : List ℕ := [
  9966332002336969002339669, 7776332002337677002377367, 9776332002337967002339677, 8876332002338867002368783,
  9876332002336897002337869, 8886332002386883002388863, 9986332002336989002338969, 9996332002339969002369993,
  8777332002378737002378773, 9777332002377379002379737, 8877332002377883002387873, 9977332002339797002339977]

private theorem b233_15_ok : b233_15.all validRow = true := rfl

private def b233_16 : List ℕ := [
  9887332002337889002387839, 9987332002337899002338799, 8888332002888383003888823, 9888332002388839002388983,
  9998332002383999002389939, 9999332002399399002399939]

private theorem b233_16_ok : b233_16.all validRow = true := rfl

private def b233 : CheckedBlock :=
  ⟨b233_0 ++ b233_1 ++ b233_2 ++ b233_3 ++ b233_4 ++ b233_5 ++ b233_6 ++ b233_7 ++ b233_8 ++ b233_9 ++ b233_10 ++ b233_11 ++ b233_12 ++ b233_13 ++ b233_14 ++ b233_15 ++ b233_16, by simp only [List.all_append, b233_0_ok, b233_1_ok, b233_2_ok, b233_3_ok, b233_4_ok, b233_5_ok, b233_6_ok, b233_7_ok, b233_8_ok, b233_9_ok, b233_10_ok, b233_11_ok, b233_12_ok, b233_13_ok, b233_14_ok, b233_15_ok, b233_16_ok, Bool.and_self]⟩

private def b234_0 : List ℕ := [
  544432000425443000444253, 644432000244463000264443, 844432000244843000424843, 944432000244493000244943,
  554432000244553000255443, 754432000234457000234547, 854432000244583000248543, 664432000246643000264463,
  764432000234467000243647, 964432000236449000243469, 874432000234847000243487, 974432000234749000234947]

private theorem b234_0_ok : b234_0.all validRow = true := rfl

private def b234_1 : List ℕ := [
  884432000248483000284483, 994432000234499000244399, 655432000245563000245653, 755432000245753000247553,
  955432000245593000254593, 665432000254663000256643, 865432000245683000245863, 965432000234659000236549,
  775432000235747000237547, 875432000234587000238547, 985432000234589000235489, 995432000234599000234959]

private theorem b234_1_ok : b234_1.all validRow = true := rfl

private def b234_2 : List ℕ := [
  766432000246637000263647, 866432000246683000268643, 776432000236477000237467, 976432000234769000234967,
  886432000248683000268843, 986432000234869000238649, 877432000237487000238477, 977432000234977000237749,
  887432000248783000278843, 997432000234799000234979, 988432000243889000248389, 998432000234989000238499]

private theorem b234_2_ok : b234_2.all validRow = true := rfl

private def b234_3 : List ℕ := [
  4444432004442443044044423, 5444432004245443004442453, 7444432002434447002444347, 8444432002448443004442483,
  6544432002444653002445463, 7544432002344457002443547, 9544432002444359002445349, 6644432002446463002464463,
  8644432002468443002486443, 9644432002344469002344649, 7744432002347447002374447, 8744432002348447002444873]

private theorem b234_3_ok : b234_3.all validRow = true := rfl

private def b234_4 : List ℕ := [
  9844432002443849002444839, 9944432002443949002449439, 5554432002545453002554543, 6554432002455643002465543,
  8554432002448553002454853, 9554432002345459002354459, 7654432002354467002434567, 8654432002446583002446853,
  7754432002345477002434577, 9754432002345479002347549, 8854432002454883002458843, 9854432002348459002354489]

private theorem b234_4_ok : b234_4.all validRow = true := rfl

private def b234_5 : List ℕ := [
  6664432002446663002464663, 7664432002364647002436647, 9664432002434669002446369, 8764432002346847002364487,
  9764432002344697002344967, 8864432002448863002484683, 9964432002364499002369449, 7774432002344777002377447,
  8774432002344787002347487, 9874432002344789002344987, 9974432002347949002349497, 8884432002448883002888443]

private theorem b234_5_ok : b234_5.all validRow = true := rfl

private def b234_6 : List ℕ := [
  9884432002344889002384849, 9994432002349499002394499, 5555432002455553002545553, 7555432002435557002535457,
  8555432002458553002545853, 6655432002465563002466553, 7655432002345657002356547, 9655432002345659002346559,
  8755432002354587002358547, 9755432002345957002347559, 8855432002458583002488553, 9955432002345599002355949]

private theorem b234_6_ok : b234_6.all validRow = true := rfl

private def b234_7 : List ℕ := [
  6665432002564663002645663, 8665432002458663002485663, 9665432002345669002356469, 7765432002347567002376457,
  8765432002345867002346587, 9865432002345869002346859, 9965432002345699002345969, 7775432002347577002437577,
  9775432002347759002347957, 8875432002345887002358487, 9875432002347859002348579, 8885432002858483004258883]

private theorem b234_7_ok : b234_7.all validRow = true := rfl

private def b234_8 : List ℕ := [
  9985432002345989002348959, 9995432002349959002359499, 7666432002364667002366647, 8666432002684663002866463,
  7766432002346677002364767, 9766432002346769002364679, 8866432002466883002486863, 9866432002366489002368469,
  8776432002364877002367487, 9776432002346779002346977, 8876432002346887002463887, 9976432002346997002349679]

private theorem b234_8_ok : b234_8.all validRow = true := rfl

private def b234_9 : List ℕ := [
  9886432002364889002384689, 9986432002349869002369489, 7777432002347777002377477, 8777432002377847002387477,
  9877432002347789002348779, 9977432002347997002349779, 8887432002487883002784883, 9887432002348897002348987,
  9997432002347999002349799, 8888432002888843004288883, 9988432002349889002388499, 9998432002348999002398499]

private theorem b234_9_ok : b234_9.all validRow = true := rfl

private def b234 : CheckedBlock :=
  ⟨b234_0 ++ b234_1 ++ b234_2 ++ b234_3 ++ b234_4 ++ b234_5 ++ b234_6 ++ b234_7 ++ b234_8 ++ b234_9, by simp only [List.all_append, b234_0_ok, b234_1_ok, b234_2_ok, b234_3_ok, b234_4_ok, b234_5_ok, b234_6_ok, b234_7_ok, b234_8_ok, b234_9_ok, Bool.and_self]⟩

private def b235_0 : List ℕ := [
  555532000552553000555253, 655532000255653000556253, 855532000285553000525583, 955532000235559000295553,
  765532000253567000255637, 865532000258563000286553, 775532000235577000275357, 975532000239557000255973,
  885532000552883000582853, 985532000255839000258539, 666532000562663000625663, 766532000263567000263657]

private theorem b235_0_ok : b235_0.all validRow = true := rfl

private def b235_1 : List ℕ := [
  966532000236659000256369, 876532000238657000253867, 976532000235679000235967, 886532000265883000288653,
  996532000235699000253969, 777532000253777000275773, 877532000235787000235877, 987532000235789000237859,
  997532000235979000235997, 888532000288583000288853, 988532000235889000238859, 999532000253999000259993]

private theorem b235_1_ok : b235_1.all validRow = true := rfl

private def b235_2 : List ℕ := [
  6555532005526553005625553, 7555532002355557002555753, 9555532002355559002553559, 6655532002655563002656553,
  8655532002555863002655853, 9655532002536559002553659, 7755532002375557002575537, 8755532002553857002555837,
  9855532002555893002558953, 9955532002359559002535959, 7665532002536657002557663, 8665532002556683002565863]

private theorem b235_2_ok : b235_2.all validRow = true := rfl

private def b235_3 : List ℕ := [
  7765532002357657002367557, 9765532002355697002356597, 8865532002558683002586853, 9865532002365589002365859,
  8775532002357587002535787, 9775532002375759002375957, 8875532002385587002385857, 9975532002355799002537599,
  9885532002355889002358859, 9985532002385599002385959, 6666532002656663005662663, 7666532002365667002366657]

private theorem b235_3_ok : b235_3.all validRow = true := rfl

private def b235_4 : List ℕ := [
  9666532002596663002656639, 8766532002356687002356867, 9766532002366957002367569, 8866532002656883002658683,
  9966532002356699002365969, 7776532002376757002537677, 8776532002357867002358677, 9876532002357689002365789,
  9976532002356799002356997, 8886532002658883002685883, 9886532002368589002368859, 9996532002365999002396959]

private theorem b235_4_ok : b235_4.all validRow = true := rfl

private def b235_5 : List ℕ := [
  7777532002375777002377757, 9777532002357977002375797, 8877532002358877002385787, 9877532002357879002358779,
  8887532002358887002583887, 9987532002358799002359789, 9997532002359997002399597, 9888532002588893002588983,
  9988532002358899002385989, 9999532002399599002993959]

private theorem b235_5_ok : b235_5.all validRow = true := rfl

private def b235 : CheckedBlock :=
  ⟨b235_0 ++ b235_1 ++ b235_2 ++ b235_3 ++ b235_4 ++ b235_5, by simp only [List.all_append, b235_0_ok, b235_1_ok, b235_2_ok, b235_3_ok, b235_4_ok, b235_5_ok, Bool.and_self]⟩

private def b236_0 : List ℕ := [
  666632000266663000626663, 866632000266683000266863, 966632000266369000269663, 776632000263677000267637,
  876632000236867000263867, 986632000236869000263869, 996632000236699000266993, 777632000237767000267737,
  977632000236779000237967, 887632000268783000276883, 987632000236879000236897, 888632000268883000288683]

private theorem b236_0_ok : b236_0.all validRow = true := rfl

private def b236_1 : List ℕ := [
  998632000239689000263899, 999632000239699000269939, 6666632002666663060666623, 8666632002666683002666863,
  9666632002366669002663669, 7766632002376667002636677, 8766632002366687002366867, 9866632002668639002668693,
  9966632002639669002669369, 7776632002367767002673677, 9776632002366797002367679, 8876632002388667002638687]

private theorem b236_1_ok : b236_1.all validRow = true := rfl

private def b236_2 : List ℕ := [
  9876632002366789002369867, 8886632002688863002866883, 9986632002366989002389669, 9996632002396969002639699,
  8777632002367877002376877, 9777632002367797002367977, 8877632002386877002387687, 9977632002369779002369977,
  9887632002378869002386789, 9987632002367899002368799, 8888632002688883002888863, 9888632002386889002388689]

private theorem b236_2_ok : b236_2.all validRow = true := rfl

private def b236_3 : List ℕ := [
  9998632002386999002389969, 9999632002369999002399699]

private theorem b236_3_ok : b236_3.all validRow = true := rfl

private def b236 : CheckedBlock :=
  ⟨b236_0 ++ b236_1 ++ b236_2 ++ b236_3, by simp only [List.all_append, b236_0_ok, b236_1_ok, b236_2_ok, b236_3_ok, Bool.and_self]⟩

private def b237_0 : List ℕ := [
  877732000237877000273787, 977732000237977000273797, 887732000238877000277883, 997732000237997000239779,
  988732000238789000238879, 998732000239879000273899, 7777732003277777007237777, 8777732002377787002777387,
  9877732002377789002378797, 9977732002377799002377997, 8887732002388877002783887, 9887732002377889002387897]

private theorem b237_0_ok : b237_0.all validRow = true := rfl

private def b237_1 : List ℕ := [
  9997732002379799002399977, 8888732002388887002883887, 9988732002389879002398789, 9998732002379899002379989]

private theorem b237_1_ok : b237_1.all validRow = true := rfl

private def b237 : CheckedBlock :=
  ⟨b237_0 ++ b237_1, by simp only [List.all_append, b237_0_ok, b237_1_ok, Bool.and_self]⟩

private def b238_0 : List ℕ := [
  888832000882883002880883, 988832000288389000288839, 999832000293899000293989, 9888832002838889002889883,
  9988832002388899002389889, 9999832002899993002939899]

private theorem b238_0_ok : b238_0.all validRow = true := rfl

private def b238 : CheckedBlock := ⟨b238_0, b238_0_ok⟩

private def b239_0 : List ℕ := [
  999932000239999000293999, 9999932002939999003999929]

private theorem b239_0_ok : b239_0.all validRow = true := rfl

private def b239 : CheckedBlock := ⟨b239_0, b239_0_ok⟩

private def b244_0 : List ℕ := [
  744442000442447002440447, 754442000244457000244547, 954442000424549000444529, 964442000442469002044649,
  774442000244747000427447, 874442000248447000284447, 984442000424849000442489, 994442000249449000429449,
  955442000424559000425549, 765442000244567000254647, 775442000245477000245747, 975442000244597000244759]

private theorem b244_0_ok : b244_0.all validRow = true := rfl

private def b244_1 : List ℕ := [
  985442000244589000244859, 766442000244667000266447, 966442000244669000246469, 876442000244687000264487,
  976442000246497000246947, 996442000264949000294649, 777442000424777000427477, 877442000244787000244877,
  987442000244897000248749, 997442000244997000249497, 988442000244889000284489, 999442000249499000294499]

private theorem b244_1_ok : b244_1.all validRow = true := rfl

private def b244_2 : List ℕ := [
  7444442004244447004424447, 9444442044444209044420449, 9544442004244549004254449, 7644442002444467004424467,
  7744442002744447004244477, 9744442002444947002494447, 9844442004248449004424489, 7554442002444557002455447,
  7654442002444657002445647, 9654442002444569002445649, 8754442002445847002454847, 9754442002444759002445749]

private theorem b244_2_ok : b244_2.all validRow = true := rfl

private def b244_3 : List ℕ := [
  9954442002449549002459449, 9664442002444669002466449, 7764442002444677002446747, 8764442002444867002448647,
  9864442002446849002464849, 9964442002444699002494469, 7774442002744747002747447, 9774442002447479002474497,
  8874442002444887004424887, 9874442002449487002449847, 9984442002444899002448949, 9994442002494949002499449]

private theorem b244_3_ok : b244_3.all validRow = true := rfl

private def b244_4 : List ℕ := [
  7555442002445557002455547, 9555442002554459002554549, 9655442002455469002456459, 7755442002445577002445757,
  8755442002445857002454587, 9855442002458459002458549, 9955442002455499002495459, 7665442002446567002456647,
  7765442002445767002447567, 9765442002445697002445769, 9865442002445689002448569, 8775442002448757002454787]

private theorem b244_4_ok : b244_4.all validRow = true := rfl

private def b244_5 : List ℕ := [
  9775442002447579002447597, 8875442002445887002448857, 9975442002445799002445979, 9885442002454889002484589,
  9985442002445899002449859, 7666442002466647002664647, 9666442002446669002464669, 8766442002468467002486467,
  9766442002464697002464769, 9966442002469469002494669, 7776442002446777002474677, 8776442002464877002474687]

private theorem b244_5_ok : b244_5.all validRow = true := rfl

private def b244_6 : List ℕ := [
  9876442002446879002448679, 9976442002464799002469479, 9886442002446889002448689, 9996442002649499002694499,
  7777442002477747002774477, 9777442002477947002494777, 8877442002448877002788447, 9877442002447897002449787,
  8887442002848847004284887, 9987442002449789002449897, 9997442002474999002494979, 9888442002488489002888449]

private theorem b244_6_ok : b244_6.all validRow = true := rfl

private def b244_7 : List ℕ := [
  9988442002448989002484899, 9999442002449999002499949]

private theorem b244_7_ok : b244_7.all validRow = true := rfl

private def b244 : CheckedBlock :=
  ⟨b244_0 ++ b244_1 ++ b244_2 ++ b244_3 ++ b244_4 ++ b244_5 ++ b244_6 ++ b244_7, by simp only [List.all_append, b244_0_ok, b244_1_ok, b244_2_ok, b244_3_ok, b244_4_ok, b244_5_ok, b244_6_ok, b244_7_ok, Bool.and_self]⟩

private def b245_0 : List ℕ := [
  755542000254557000255457, 765542000246557000255467, 965542000254659000255469, 875542000245587000254857,
  975542000245759000255947, 995542000254959000255499, 966542000246569000256469, 776542000246577000264577,
  876542000248657000265847, 986542000248569000254869, 996542000246599000249659, 777542000254777000277547]

private theorem b245_0_ok : b245_0.all validRow = true := rfl

private def b245_1 : List ℕ := [
  977542000245977000247579, 887542000248587000254887, 987542000245789000245897, 998542000245899000245989,
  999542000259499000259949, 9555542002555459002555549, 7655542002455657002456557, 7755542002455577002545757,
  9755542002495557002545759, 9855542002455589002485559, 7665542002465657002546657, 9665542002456569002546569]

private theorem b245_1_ok : b245_1.all validRow = true := rfl

private def b245_2 : List ℕ := [
  8765542002465587002485657, 9765542002455679002456759, 9965542002455699002455969, 7775542002547757002574757,
  8775542002475587002475857, 9875542002455897002455987, 9975542002455979002459579, 9885542002455889002488559,
  9995542002495599002594959, 9666542002546669002564669, 7766542002456767002457667, 8766542002458667002466587]

private theorem b245_2_ok : b245_2.all validRow = true := rfl

private def b245_3 : List ℕ := [
  9866542002456869002458669, 9966542002469659002549669, 7776542002465777002546777, 9776542002457967002459767,
  8876542002458867002485687, 9876542002456879002457869, 9986542002456989002459869, 9996542002456999002549699,
  8777542002475787002587747, 9777542002457797002459777, 8877542002475887002478587, 9977542002457997002475799]

private theorem b245_3_ok : b245_3.all validRow = true := rfl

private def b245_4 : List ℕ := [
  9887542002458879002478589, 9987542002457899002459789, 9888542002584889002848589, 9998542002485999002498599,
  9999542002499599002959949]

private theorem b245_4_ok : b245_4.all validRow = true := rfl

private def b245 : CheckedBlock :=
  ⟨b245_0 ++ b245_1 ++ b245_2 ++ b245_3 ++ b245_4, by simp only [List.all_append, b245_0_ok, b245_1_ok, b245_2_ok, b245_3_ok, b245_4_ok, Bool.and_self]⟩

private def b246_0 : List ℕ := [
  766642000266647000462667, 776642000266477000267647, 976642000246769000264697, 986642000246689000266489,
  877642000246787000264787, 977642000247697000247769, 887642000248867000268487, 997642000246979000249967,
  988642000246889000248869, 998642000246899000264899, 7666642002666647004266667, 7766642002476667002666747]

private theorem b246_0_ok : b246_0.all validRow = true := rfl

private def b246_1 : List ℕ := [
  9766642002496667002646769, 9866642002466869002486669, 8776642002466787002467867, 9776642002466797002466977,
  8876642002468867002486867, 9976642002469679002476699, 9886642002486689002664889, 9986642002468969002469869,
  7777642002677747002767477, 8777642002468777002476787, 9877642002476987002477689, 9977642002467979002479679]

private theorem b246_1_ok : b246_1.all validRow = true := rfl

private def b246_2 : List ℕ := [
  8887642002488687002688487, 9887642002468789002486987, 9997642002469979002496799, 9988642002469889002488699,
  9998642002469899002469989]

private theorem b246_2_ok : b246_2.all validRow = true := rfl

private def b246 : CheckedBlock :=
  ⟨b246_0 ++ b246_1 ++ b246_2, by simp only [List.all_append, b246_0_ok, b246_1_ok, b246_2_ok, Bool.and_self]⟩

private def b247_0 : List ℕ := [
  777742000274777000277747, 877742000274787000277847, 987742000247879000248779, 997742000247799000247997,
  888742000248887000488287, 988742000247889000248789, 999742000247999000279949, 7777742002477777002774777,
  9777742002747977002749777, 8877742002478877002487787, 9877742002477987002479787, 8887742002488877002848787]

private theorem b247_0_ok : b247_0.all validRow = true := rfl

private def b247_1 : List ℕ := [
  9987742002477899002478997, 9997742002499779002779949, 9888742002848789002848897, 9988742002478899002488799,
  9999742002499997002799499]

private theorem b247_1_ok : b247_1.all validRow = true := rfl

private def b247 : CheckedBlock :=
  ⟨b247_0 ++ b247_1, by simp only [List.all_append, b247_0_ok, b247_1_ok, Bool.and_self]⟩

private def b248_0 : List ℕ := [
  998842000284899000284989, 999842000249989000294989, 9888842002888489008284889, 9998842002498989002849989,
  9999842002489999002499989]

private theorem b248_0_ok : b248_0.all validRow = true := rfl

private def b248 : CheckedBlock := ⟨b248_0, b248_0_ok⟩

private def b255_0 : List ℕ := [
  755552000555257002505557, 955552005052559005255059, 965552000255659000552659, 775552000255757000527557,
  875552000255587000285557, 985552000255589000255859, 995552000525599000559259, 766552000255667000256567,
  776552000255767000256577, 976552000255679000256579, 986552000255869000256589, 877552000255877000257857]

private theorem b255_0_ok : b255_0.all validRow = true := rfl

private def b255_1 : List ℕ := [
  977552000255977000259577, 887552000255887000525887, 997552000275599000295759, 988552000288559000558289,
  998552000255989000258959, 7555552005555527055550527, 7655552005555267005556527, 9655552002555569002556559,
  8755552002555587002855557, 9755552002555957005257559, 9955552002595559002955559, 9665552002555669002556569]

private theorem b255_1_ok : b255_1.all validRow = true := rfl

private def b255_2 : List ℕ := [
  7765552002555767002556577, 8765552002555687002555867, 9865552002585659002658559, 9965552002555699005256599,
  7775552002557757002575757, 9775552002555779002557957, 8875552002855857005285587, 9875552002555897002559587,
  9985552002555989002558599, 9995552002559959002599559, 7666552002566567005625667, 7766552002566757002656757]

private theorem b255_2_ok : b255_2.all validRow = true := rfl

private def b255_3 : List ℕ := [
  9766552002565679002565769, 9866552002556689002566589, 8776552002556877002568757, 9776552002556977002557697,
  8876552002588567002685587, 9976552002556997002559769, 9886552002586589002655889, 9986552002565989002585969,
  7777552002557777002575777, 8777552002575787002575877, 9877552002557879002557897, 9977552002559797002575799]

private theorem b255_3_ok : b255_3.all validRow = true := rfl

private def b255_4 : List ℕ := [
  8887552005288587005828587, 9887552002557889002558879, 9997552002557999002595979, 9988552002585899002589859,
  9998552002559989002589599]

private theorem b255_4_ok : b255_4.all validRow = true := rfl

private def b255 : CheckedBlock :=
  ⟨b255_0 ++ b255_1 ++ b255_2 ++ b255_3 ++ b255_4, by simp only [List.all_append, b255_0_ok, b255_1_ok, b255_2_ok, b255_3_ok, b255_4_ok, Bool.and_self]⟩

private def b256_0 : List ℕ := [
  766652000526667000652667, 966652000562669000665629, 876652000256687000266587, 976652000256967000259667,
  996652000256699000266599, 777652000275677000275767, 877652000256877000257687, 987652000257689000257869,
  997652000256799000259697, 988652000256889000286589, 999652000295699000299569, 7666652002566667002665667]

private theorem b256_0_ok : b256_0.all validRow = true := rfl

private def b256_1 : List ℕ := [
  9666652002665669002666659, 8766652002566687002566867, 9766652002566679002569667, 9966652002566699002596669,
  7776652002567767002576767, 8776652002566787002586767, 9876652002566897002568697, 9976652002566997002576699,
  9886652002568689002568869, 9996652002569969002596969, 7777652002577767002677757, 9777652002567779002567977]

private theorem b256_1_ok : b256_1.all validRow = true := rfl

private def b256_2 : List ℕ := [
  8877652002588767002657887, 9877652002567879002567987, 8887652002685887002868857, 9987652002568997002569789,
  9997652002569799002569979, 9888652002588689002588869, 9988652002586989002588969, 9999652002659999002695999]

private theorem b256_2_ok : b256_2.all validRow = true := rfl

private def b256 : CheckedBlock :=
  ⟨b256_0 ++ b256_1 ++ b256_2, by simp only [List.all_append, b256_0_ok, b256_1_ok, b256_2_ok, Bool.and_self]⟩

private def b257_0 : List ℕ := [
  777752000277577000277757, 977752000257797000277579, 887752000258787000287857, 987752000257879000257987,
  888752000258887000582887, 998752000257989000285979, 999752000275999000529979, 8777752002577877002757877,
  9777752002579777002777597, 8877752002578787002587877, 9977752002579977002597779, 9887752002577889002578879]

private theorem b257_0_ok : b257_0.all validRow = true := rfl

private def b257_1 : List ℕ := [
  9987752002577899002577989, 8888752002885887005882887, 9888752002587889002588897, 9998752002579989002589799,
  9999752002579999002795999]

private theorem b257_1_ok : b257_1.all validRow = true := rfl

private def b257 : CheckedBlock :=
  ⟨b257_0 ++ b257_1, by simp only [List.all_append, b257_0_ok, b257_1_ok, Bool.and_self]⟩

private def b258_0 : List ℕ := [
  988852000825889000828859, 998852000289589000289859, 9988852002588899005298889, 9998852002598899002598989]

private theorem b258_0_ok : b258_0.all validRow = true := rfl

private def b258 : CheckedBlock := ⟨b258_0, b258_0_ok⟩

private def b259_0 : List ℕ := [
  999952000529999000999529, 9999952002599999002995999]

private theorem b259_0_ok : b259_0.all validRow = true := rfl

private def b259 : CheckedBlock := ⟨b259_0, b259_0_ok⟩

private def b266_0 : List ℕ := [
  966662000666269006066629, 776662000266677000266767, 876662000266687000266867, 986662000266689000662689,
  996662000296669000666929, 777662000267677000276767, 977662000266797000266977, 887662000286687000626887,
  987662000266897000276869, 998662000266899000268969, 999662000266999000296969, 9666662006666269066662069]

private theorem b266_0_ok : b266_0.all validRow = true := rfl

private def b266_1 : List ℕ := [
  7766662002667667002766667, 8766662002686667002866667, 9866662002668669002686669, 9966662002666969002669669,
  7776662002766677002776667, 9776662002666779002669767, 8876662002666887002688667, 9876662002666987002667689,
  9986662006269689006296869, 9996662002669699002696699, 8777662002686777002687677, 9777662002667779002677769]

private theorem b266_1_ok : b266_1.all validRow = true := rfl

private def b266_2 : List ℕ := [
  8877662002667887002668877, 9977662002667799002667979, 9887662002668879002686897, 9987662002667989002669789,
  9888662002668889002686889, 9998662002668999002689699, 9999662002969699006699929]

private theorem b266_2_ok : b266_2.all validRow = true := rfl

private def b266 : CheckedBlock :=
  ⟨b266_0 ++ b266_1 ++ b266_2, by simp only [List.all_append, b266_0_ok, b266_1_ok, b266_2_ok, Bool.and_self]⟩

private def b267_0 : List ℕ := [
  877762000267877000268777, 977762000267797000276779, 887762000267887000278687, 997762000269779000279679,
  988762000268789000268897, 998762000267899000268979, 7777762002777767007276777, 8777762002687777002787767,
  9877762002679877002687779, 9977762002697797002697977, 8887762002678887002688787, 9887762002678789002687879]

private theorem b267_0_ok : b267_0.all validRow = true := rfl

private def b267_1 : List ℕ := [
  9997762002679979002697997, 8888762002688887008682887, 9988762002687899002688799, 9998762002679899002687999]

private theorem b267_1_ok : b267_1.all validRow = true := rfl

private def b267 : CheckedBlock :=
  ⟨b267_0 ++ b267_1, by simp only [List.all_append, b267_0_ok, b267_1_ok, Bool.and_self]⟩

private def b268_0 : List ℕ := [
  988862000288689002088869, 999862000268999000286999, 9888862006288889006888289, 9988862002689889002886899,
  9999862002699989002969899]

private theorem b268_0_ok : b268_0.all validRow = true := rfl

private def b268 : CheckedBlock := ⟨b268_0, b268_0_ok⟩

private def b269_0 : List ℕ := [
  999962000299699000299969, 9999962002699999006999299]

private theorem b269_0_ok : b269_0.all validRow = true := rfl

private def b269 : CheckedBlock := ⟨b269_0, b269_0_ok⟩

private def b277_0 : List ℕ := [
  777772000727777000777277, 877772000277787000727877, 987772000277789000277897, 997772000279779000279977,
  888772000287887000288877, 988772000277889000278879, 999772000277999000299977, 7777772007727777007772777,
  9777772002777977007727779, 8877772002778877002877877, 9877772002778779002779787, 8887772002877887007288877]

private theorem b277_0_ok : b277_0.all validRow = true := rfl

private def b277_1 : List ℕ := [
  9987772002778799002799787, 9997772002799779002799977, 9888772002788987002878879, 9988772002778989002788979,
  9999772002797999002979997]

private theorem b277_1_ok : b277_1.all validRow = true := rfl

private def b277 : CheckedBlock :=
  ⟨b277_0 ++ b277_1, by simp only [List.all_append, b277_0_ok, b277_1_ok, Bool.and_self]⟩

private def b278_0 : List ℕ := [
  888872000888287000888827, 998872000288979000288997, 999872000297989000298799, 8888872002888887088808827,
  9888872002788889002888789, 9998872002798899002798989, 9999872002799899002799989]

private theorem b278_0_ok : b278_0.all validRow = true := rfl

private def b278 : CheckedBlock := ⟨b278_0, b278_0_ok⟩

private def b288_0 : List ℕ := [
  988882000828889002888089, 998882000288989000289889, 9988882008288899008882989, 9998882002988899008289899]

private theorem b288_0_ok : b288_0.all validRow = true := rfl

private def b288 : CheckedBlock := ⟨b288_0, b288_0_ok⟩

private def b289_0 : List ℕ := [
  999982000289999000298999, 9999982002998999008992999]

private theorem b289_0_ok : b289_0.all validRow = true := rfl

private def b289 : CheckedBlock := ⟨b289_0, b289_0_ok⟩

private def b299_0 : List ℕ := [
  999992002999099009092999, 9999992002999999009929999]

private theorem b299_0_ok : b299_0.all validRow = true := rfl

private def b299 : CheckedBlock := ⟨b299_0, b299_0_ok⟩

private def b333_0 : List ℕ := [
  433333000333433000334333, 533333000333533000353333, 733333000333337000733333, 833333000333383003033383,
  443333000343433003344303, 643333000334363000363343, 743333000337343000343337, 943333000333349000333439,
  553333000533353000535333, 653333000333563000335633, 853333000335383000335833, 953333000333539000953333]

private theorem b333_0_ok : b333_0.all validRow = true := rfl

private def b333_1 : List ℕ := [
  763333000333367000333673, 863333000363833000383633, 773333000333737000733373, 973333000333397000333793,
  883333000338383000383833, 983333000338339000383393, 544333000343543000344353, 644333000334643000344363,
  844333000334843000348433, 944333000333449000334349, 554333000335453000345533, 754333000333457000334753]

private theorem b333_1_ok : b333_1.all validRow = true := rfl

private def b333_2 : List ℕ := [
  854333000335843000338543, 664333000336463000336643, 764333000333647000334637, 964333000334693000334963,
  874333000334387000334783, 974333000333479000333497, 884333000348833000383483, 994333000334993000339943,
  655333000335653000353653, 755333000357353000373553, 955333000335539000335953, 665333000335663000336563]

private theorem b333_2_ok : b333_2.all validRow = true := rfl

private def b333_3 : List ℕ := [
  865333000338563000633583, 965333000335693000336593, 775333000333757000337537, 875333000333857000337583,
  985333000333589000335893, 995333000333959000339539, 766333000333667000363367, 866333000336683000336863,
  776333000336773000337367, 976333000333679000333769, 886333000338683000368833, 986333000336983000338369]

private theorem b333_3_ok : b333_3.all validRow = true := rfl

private def b333_4 : List ℕ := [
  877333000333787000337837, 977333000333779000337397, 887333000383837000388373, 997333000333997000393739,
  988333000338389000338839, 998333000333989000338993, 4333333003333433003433333, 5333333003353333050333333,
  7333333003333373003337333, 8333333003333383038303333, 4433333003343343003343433, 6433333003346333003363343]

private theorem b333_4_ok : b333_4.all validRow = true := rfl

private def b333_5 : List ℕ := [
  7433333003334337003334733, 9433333003333439003333943, 5533333003335533003353533, 6533333003333653003533363,
  8533333003335833008353333, 9533333003333593003339353, 7633333003363733003376333, 8633333003336383003336833,
  7733333003333773007337333, 9733333003333397003333739, 8833333003383383003833833, 9833333003333893003338339]

private theorem b333_5_ok : b333_5.all validRow = true := rfl

private def b333_6 : List ℕ := [
  5443333003334543003343453, 6443333003344633003363443, 8443333003334843003344833, 9443333003334493003334943,
  5543333003343553003433553, 7543333003334753003335743, 8543333003343853003345383, 6643333003334663003336643,
  7643333003334673003337643, 9643333003333469003334963, 8743333003338437003343387, 9743333003333497003333749]

private theorem b333_6_ok : b333_6.all validRow = true := rfl

private def b333_7 : List ℕ := [
  8843333003384383003388433, 9943333003334399003334939, 6553333003355633003365533, 7553333003335537003335573,
  9553333003335359003335593, 6653333003336563003353663, 8653333003336583003353683, 9653333003335369003339563,
  7753333003335737003353773, 8753333003337583003338537, 9853333003335389003338593, 9953333003359393003393359]

private theorem b333_7_ok : b333_7.all validRow = true := rfl

private def b333_8 : List ℕ := [
  7663333003363673003367363, 8663333003368633003386363, 7763333003333767003337637, 9763333003333679003333697,
  8863333003363883003383683, 9863333003338369003338639, 8773333003333787003337837, 9773333003333977003337379,
  8873333003337883003338873, 9973333003339937003379393, 9883333003338893003383893, 9983333003338939003339893]

private theorem b333_8_ok : b333_8.all validRow = true := rfl

private def b333_9 : List ℕ := [
  4444333003344443003434443, 5444333003344543003354443, 7444333003343447003433447, 8444333003483443003484433,
  6544333003365443003435463, 7544333003343547003347543, 9544333003334549003345439, 6644333003346463003464633,
  8644333003346843003436483, 9644333003343469003343649, 7744333003337447003344377, 8744333003344387003347843]

private theorem b333_9_ok : b333_9.all validRow = true := rfl

private def b333_10 : List ℕ := [
  9844333003344389003348349, 9944333003339449003343499, 5554333003354553003355453, 6554333003355643003364553,
  8554333003354853003358543, 9554333003334559003343559, 7654333003336547003345763, 8654333003348563003354683,
  7754333003335747003343757, 9754333003334579003335749, 8854333003348853003384583, 9854333003335489003338549]

private theorem b333_10_ok : b333_10.all validRow = true := rfl

private def b333_11 : List ℕ := [
  6664333003346663003366463, 7664333003336467003364637, 9664333003336469003336649, 8764333003347683003348673,
  9764333003334679003334967, 8864333003346883003384863, 9964333003343699003349639, 7774333003343777003374377,
  8774333003334787003337847, 9874333003334789003334879, 9974333003349793003373499, 8884333003384883003843883]

private theorem b333_11_ok : b333_11.all validRow = true := rfl

private def b333_12 : List ℕ := [
  9884333003334889003338849, 9994333003334999003339949, 5555333003355553003553553, 7555333003355357003533557,
  8555333003355853003535853, 6655333003355663003365563, 7655333003335567003356357, 9655333003355369003356539,
  8755333003338557003353587, 9755333003335597003353579, 8855333003358853003385583, 9955333003335599003353599]

private theorem b333_12_ok : b333_12.all validRow = true := rfl

private def b333_13 : List ℕ := [
  6665333003566363003656363, 8665333003365683003365863, 9665333003335669003336569, 7765333003335677003353767,
  8765333003335867003353687, 9865333003353869003356389, 9965333003339659003356993, 7775333003335777003337577,
  9775333003337759003359773, 8875333003388573003388753, 9875333003335789003338597, 8885333003385883003588383]

private theorem b333_13_ok : b333_13.all validRow = true := rfl

private def b333_14 : List ℕ := [
  9985333003339859003383959, 9995333003335999003393959, 7666333003363667003366367, 8666333003636683003666833,
  7766333003336677003363677, 9766333003336967003337669, 8866333003386683003386863, 9866333003336689003366983,
  8776333003338767003367387, 9776333003336779003336797, 8876333003336887003363887, 9976333003336979003337969]

private theorem b333_14_ok : b333_14.all validRow = true := rfl

private def b333_15 : List ℕ := [
  9886333003338689003386839, 9986333003336899003368993, 7777333003337777003377377, 8777333003373787003377837,
  9877333003337879003338977, 9977333003337979003339797, 8887333003388387003388837, 9887333003337889003338879,
  9997333003339979003379939, 8888333003838883003888383, 9988333003338899003338989, 9998333003339989003383999]

private theorem b333_15_ok : b333_15.all validRow = true := rfl

private def b333 : CheckedBlock :=
  ⟨b333_0 ++ b333_1 ++ b333_2 ++ b333_3 ++ b333_4 ++ b333_5 ++ b333_6 ++ b333_7 ++ b333_8 ++ b333_9 ++ b333_10 ++ b333_11 ++ b333_12 ++ b333_13 ++ b333_14 ++ b333_15, by simp only [List.all_append, b333_0_ok, b333_1_ok, b333_2_ok, b333_3_ok, b333_4_ok, b333_5_ok, b333_6_ok, b333_7_ok, b333_8_ok, b333_9_ok, b333_10_ok, b333_11_ok, b333_12_ok, b333_13_ok, b333_14_ok, b333_15_ok, Bool.and_self]⟩

private def b334_0 : List ℕ := [
  444433000444343004043443, 544433000344453000344543, 744433000334447000344347, 844433000344483000344843,
  654433000344653000345463, 754433000334547000343547, 954433000334549000335449, 664433000364643000436463,
  864433000344683000344863, 964433000343649000344639, 774433000347437000373447, 874433000334487000344873]

private theorem b334_0_ok : b334_0.all validRow = true := rfl

private def b334_1 : List ℕ := [
  984433000338449000343489, 994433000349493000394943, 555433000354553000435553, 655433000346553000355463,
  855433000345853000348553, 955433000335459000343559, 765433000345637000345673, 865433000348563000364583,
  775433000335477000335747, 975433000334759000343579, 885433000348583000354883, 985433000343589000353489]

private theorem b334_1_ok : b334_1.all validRow = true := rfl

private def b334_2 : List ℕ := [
  666433000366463000463663, 766433000334667000343667, 966433000336649000346369, 876433000343687000346873,
  976433000339467000343769, 886433000364883000483863, 996433000334699000336499, 777433000334777000347773,
  877433000334787000334877, 987433000334897000334987, 997433000337949000339749, 888433000348883000388483]

private theorem b334_2_ok : b334_2.all validRow = true := rfl

private def b334_3 : List ℕ := [
  988433000334889000348389, 999433000349399000349939, 4444433003444443004344443, 6444433004443463004446433,
  7444433003444743003447443, 9444433003344449003444349, 5544433003455443004345543, 6544433003444563003444653,
  8544433003448453003454483, 9544433003445493003445943, 7644433003344647003434467, 8644433003446843003448463]

private theorem b334_3_ok : b334_3.all validRow = true := rfl

private def b334_4 : List ℕ := [
  7744433003347447003447347, 9744433003344749003349447, 8844433003844843004348843, 9844433003434489003444893,
  5554433003555443004355453, 7554433003344557003345457, 8554433003445853003448553, 6654433003465463003466543,
  7654433003345467003346457, 9654433003346549003354649, 8754433003344587003345847, 9754433003345479003347459]

private theorem b334_4_ok : b334_4.all validRow = true := rfl

private def b334_5 : List ℕ := [
  8854433003448583003448853, 9954433003394459003435499, 6664433003466643003646463, 8664433003448663003464683,
  9664433003346649003364469, 7764433003347647003367447, 8764433003348647003384467, 9864433003364489003438469,
  9964433003349469003349649, 7774433003374477003374747, 9774433003344977003347749, 8874433003384847003434887]

private theorem b334_5_ok : b334_5.all validRow = true := rfl

private def b334_6 : List ℕ := [
  9874433003344897003344987, 8884433003884843004388843, 9984433003344899003443989, 9994433003449939003494399,
  6555433003455563003456553, 7555433003435557003535547, 9555433003355459003453559, 6655433003456653003645563,
  8655433003458563003485563, 9655433003345659003346559, 7755433003345757003355747, 8755433003345857003348557]

private theorem b334_6_ok : b334_6.all validRow = true := rfl

private def b334_7 : List ℕ := [
  9855433003355489003358549, 9955433003354599003355949, 7665433003354667003365647, 8665433003456863003465863,
  7765433003346757003367457, 9765433003345679003345967, 8865433003458863003546883, 9865433003346589003346859,
  8775433003345877003348577, 9775433003357479003359747, 8875433003358847003384587, 9975433003347599003347959]

private theorem b334_7_ok : b334_7.all validRow = true := rfl

private def b334_8 : List ℕ := [
  9885433003388459003435889, 9985433003345989003348599, 6666433004636663004666633, 7666433003366647003463667,
  9666433003346669003466369, 8766433003346867003364687, 9766433003349667003364679, 8866433003468863003486863,
  9966433003369469003369649, 7776433003347677003347767, 8776433003346877003347867, 9876433003347689003364897]

private theorem b334_8_ok : b334_8.all validRow = true := rfl

private def b334_9 : List ℕ := [
  9976433003346979003347699, 8886433003868483003886843, 9886433003368489003386849, 9996433003346999003349699,
  7777433003473777003477377, 9777433003347779003349777, 8877433003347887003384877, 9877433003347879003347987,
  8887433003348887003438887, 9987433003347989003378499, 9997433003394799003473999, 9888433003388849003438889]

private theorem b334_9_ok : b334_9.all validRow = true := rfl

private def b334_10 : List ℕ := [
  9988433003388499003388949, 9999433003349999003394999]

private theorem b334_10_ok : b334_10.all validRow = true := rfl

private def b334 : CheckedBlock :=
  ⟨b334_0 ++ b334_1 ++ b334_2 ++ b334_3 ++ b334_4 ++ b334_5 ++ b334_6 ++ b334_7 ++ b334_8 ++ b334_9 ++ b334_10, by simp only [List.all_append, b334_0_ok, b334_1_ok, b334_2_ok, b334_3_ok, b334_4_ok, b334_5_ok, b334_6_ok, b334_7_ok, b334_8_ok, b334_9_ok, b334_10_ok, Bool.and_self]⟩

private def b335_0 : List ℕ := [
  555533003555053005053553, 755533000335557000353557, 855533000355853000538553, 665533000356563000535663,
  765533000335567000353567, 965533000359563000369553, 875533000335857000355783, 975533000335579000335957,
  885533000583853000585383, 995533000355939000359539, 666533000356663000563663, 866533000365683000366853]

private theorem b335_0_ok : b335_0.all validRow = true := rfl

private def b335_1 : List ℕ := [
  966533000335669000356693, 776533000336577000336757, 876533000336587000336857, 986533000335689000338659,
  996533000336599000339659, 777533000353777000357377, 977533000337759000337957, 887533000338857000357883,
  987533000335879000335897, 888533000588383000838583, 998533000338959000339589, 999533000335999000339959]

private theorem b335_1_ok : b335_1.all validRow = true := rfl

private def b335_2 : List ℕ := [
  5555533055555033055505353, 6555533003565553005355563, 8555533003558553005535853, 9555533003553559003555953,
  7655533003356557003555763, 8655533003556583003556853, 7755533003355577003355757, 9755533003357559003535579,
  8855533003555883003558853, 9855533003358559003385559, 6665533003665653006356653, 7665533003356567003356657]

private theorem b335_2_ok : b335_2.all validRow = true := rfl

private def b335_3 : List ℕ := [
  9665533003355669003365569, 8765533003355867003358567, 9765533003359567003365597, 8865533003558683003568853,
  9965533003355699003359569, 7775533003355777003357577, 8775533003375857003385757, 9875533003359857003378559,
  9975533003355997003359597, 8885533003558883003858583, 9885533003385589003385859, 9995533003359959003539959]

private theorem b335_3_ok : b335_3.all validRow = true := rfl

private def b335_4 : List ℕ := [
  6666533003656663005366663, 8666533003666583003666853, 9666533003366659003536669, 7766533003357667003366577,
  8766533003365867003368657, 9866533003358669003366589, 9966533003356699003359669, 7776533003356777003357677,
  9776533003356797003357769, 8876533003356887003368857, 9876533003356987003357689, 8886533003568883003586883]

private theorem b335_4_ok : b335_4.all validRow = true := rfl

private def b335_5 : List ℕ := [
  9986533003359689003359869, 9996533003356999003369599, 8777533003357877003377587, 9777533003357779003357797,
  8877533003358787003378857, 9977533003357799003357979, 9887533003358987003378589, 9987533003357899003358799,
  8888533003588883005888383, 9888533003358889003388589, 9998533003359899003359989, 9999533003395999003399959]

private theorem b335_5_ok : b335_5.all validRow = true := rfl

private def b335 : CheckedBlock :=
  ⟨b335_0 ++ b335_1 ++ b335_2 ++ b335_3 ++ b335_4 ++ b335_5, by simp only [List.all_append, b335_0_ok, b335_1_ok, b335_2_ok, b335_3_ok, b335_4_ok, b335_5_ok, Bool.and_self]⟩

private def b336_0 : List ℕ := [
  766633000336667000367663, 866633000366683000636863, 776633000336767000363677, 976633000336769000337669,
  886633000683863000836683, 986633000336689000338669, 877633000337867000368737, 977633000336977000337697,
  887633000336887000338687, 997633000336799000336997, 988633000363889000383869, 998633000336899000336989]

private theorem b336_0_ok : b336_0.all validRow = true := rfl

private def b336_1 : List ℕ := [
  7666633003636667003766663, 8666633003686663006366683, 7766633003366677003366767, 9766633003366679003367669,
  8866633006386683006668833, 9866633003366689003663689, 8776633003366877003367687, 9776633003366977003367697,
  8876633003663887003668837, 9976633003369679003369697, 9886633003668389003668893, 9986633003366899003366989]

private theorem b336_1_ok : b336_1.all validRow = true := rfl

private def b336_2 : List ℕ := [
  7777633003673777003737677, 8777633003367787003368777, 9877633003367789003368779, 9977633003369797003376979,
  8887633003388687003688837, 9887633003368789003386897, 9997633003396979003396997, 8888633003888683006838883,
  9988633003368899003386899, 9998633003389699003689993]

private theorem b336_2_ok : b336_2.all validRow = true := rfl

private def b336 : CheckedBlock :=
  ⟨b336_0 ++ b336_1 ++ b336_2, by simp only [List.all_append, b336_0_ok, b336_1_ok, b336_2_ok, Bool.and_self]⟩

private def b337_0 : List ℕ := [
  777733000373777000377737, 877733000338777000377387, 987733000373987000378379, 997733000379397000393779,
  888733000378883000388837, 988733000339887000378893, 999733000337999000339799, 7777733003777377007337777,
  9777733003773797003777379, 8877733003377887003378787, 9877733003377879003379877, 8887733003387887003388877]

private theorem b337_0_ok : b337_0.all validRow = true := rfl

private def b337_1 : List ℕ := [
  9987733003378799003378997, 9997733003377999003379799, 9888733003378889003388789, 9988733003387899003388799,
  9999733003399997003739999]

private theorem b337_1_ok : b337_1.all validRow = true := rfl

private def b337 : CheckedBlock :=
  ⟨b337_0 ++ b337_1, by simp only [List.all_append, b337_0_ok, b337_1_ok, Bool.and_self]⟩

private def b338_0 : List ℕ := [
  888833003888083008038883, 998833000389839000838399, 999833000338999000389399, 8888833008838883008883883,
  9888833003888389003888893, 9998833003388999003389989, 9999833003399899003839999]

private theorem b338_0_ok : b338_0.all validRow = true := rfl

private def b338 : CheckedBlock := ⟨b338_0, b338_0_ok⟩

private def b344_0 : List ℕ := [
  444443000444443044400443, 644443000444463000644443, 744443000444347000444473, 944443000444349000494443,
  554443000444553000445453, 654443000445463000645443, 854443000454483000454843, 954443000434459000444539,
  764443000346447000364447, 864443000444863000464483, 774443000374447000447743, 974443000344479000344497]

private theorem b344_0_ok : b344_0.all validRow = true := rfl

private def b344_1 : List ℕ := [
  884443000444883000448843, 984443000434849000443489, 555443000545543000554453, 755443000345547000445537,
  855443000445583000445853, 665443000465463000465643, 765443000344567000345647, 965443000354469000356449,
  875443000344587000344857, 975443000344759000344957, 885443000445883000448853, 995443000344599000344959]

private theorem b344_1_ok : b344_1.all validRow = true := rfl

private def b344_2 : List ℕ := [
  666443000464663000646643, 866443000446863000466483, 966443000346469000346649, 776443000364747000436477,
  876443000368447000434867, 986443000346849000384469, 996443000344969000364499, 777443000347747000443777,
  977443000344797000349477, 887443000344887000348487, 987443000344987000347489, 888443000448883000848843]

private theorem b344_2_ok : b344_2.all validRow = true := rfl

private def b344_3 : List ℕ := [
  998443000348949000349849, 999443000349499000349949, 5444443004445443004544443, 6444443004464443006444443,
  8444443004444483004448443, 9444443003444449004434449, 5544443004445453004445543, 7544443004435447004444357,
  8544443004548443004845443, 6644443004444663004446643, 7644443003444647004344467, 9644443004344649004364449]

private theorem b344_3_ok : b344_3.all validRow = true := rfl

private def b344_4 : List ℕ := [
  8744443003484447004384447, 9744443003744449004344479, 8844443004484483004844843, 9944443003444499003449449,
  6554443004446553004454563, 7554443003454457003455447, 9554443003445459003445549, 6654443004445663004456643,
  8654443004446583004446853, 9654443003444569003445649, 7754443003444577003474547, 8754443003444587003445487]

private theorem b344_4_ok : b344_4.all validRow = true := rfl

private def b344_5 : List ℕ := [
  9854443003454489003844549, 9954443003445499003449549, 7664443003444667003464647, 8664443004446683004446863,
  7764443003444767003446477, 9764443003444967003447469, 8864443004448863004468843, 9864443003448649003464849,
  8774443003444787003444877, 9774443003447749003447947, 8874443003844847003848447, 9974443003444799003449497]

private theorem b344_5_ok : b344_5.all validRow = true := rfl

private def b344_6 : List ℕ := [
  9884443003484489003488449, 9984443003444899003444989, 5555443004554553005455543, 6555443004456553004465553,
  8555443004548553004555843, 9555443003544559003555449, 7655443003445567003456547, 8655443004455863004458563,
  7755443003447557003544577, 9755443003445597003445759, 8855443004485853004488553, 9855443003455489003485549]

private theorem b344_6_ok : b344_6.all validRow = true := rfl

private def b344_7 : List ℕ := [
  6665443004456663004564663, 7665443003445667003446567, 9665443003446659003466549, 8765443003446857003454687,
  9765443003445769003454679, 8865443004485683004548683, 9965443003446959003459649, 7775443003447757003475477,
  8775443003445787003454877, 9875443003445789003447859, 9975443003447599003447959, 8885443004485883004488853]

private theorem b344_7_ok : b344_7.all validRow = true := rfl

private def b344_8 : List ℕ := [
  9885443003448859003454889, 9995443003445999003449599, 6666443004666463004666643, 8666443004466863004468663,
  9666443003446669003466469, 7766443003467467003467647, 8766443003446687003446867, 9866443003464689003466849,
  9966443003449669003464969, 7776443003447767003474677, 9776443003447679003449767, 8876443003446887003448867]

private theorem b344_8_ok : b344_8.all validRow = true := rfl

private def b344_9 : List ℕ := [
  9876443003446789003476489, 8886443004468883004486883, 9986443003449689003468499, 9996443003449969003494969,
  8777443003448777003478477, 9777443003474797003747479, 8877443003448787003448877, 9977443003447799003477499,
  9887443003448897003484879, 9987443003447989003448799, 8888443004884883008448883, 9888443003448889003484889]

private theorem b344_9_ok : b344_9.all validRow = true := rfl

private def b344_10 : List ℕ := [
  9998443003449989003494899, 9999443003494999003499499]

private theorem b344_10_ok : b344_10.all validRow = true := rfl

private def b344 : CheckedBlock :=
  ⟨b344_0 ++ b344_1 ++ b344_2 ++ b344_3 ++ b344_4 ++ b344_5 ++ b344_6 ++ b344_7 ++ b344_8 ++ b344_9 ++ b344_10, by simp only [List.all_append, b344_0_ok, b344_1_ok, b344_2_ok, b344_3_ok, b344_4_ok, b344_5_ok, b344_6_ok, b344_7_ok, b344_8_ok, b344_9_ok, b344_10_ok, Bool.and_self]⟩

private def b345_0 : List ℕ := [
  655543000456553000654553, 755543000355457000455537, 955543000355549000435559, 665543000456653000466553,
  865543000455683000455863, 965543000345659000346559, 775543000345577000345757, 875543000354587000355847,
  985543000348559000358459, 995543000345599000355499, 766543000346657000354667, 866543000456683000458663]

private theorem b345_0_ok : b345_0.all validRow = true := rfl

private def b345_1 : List ℕ := [
  776543000354677000365747, 976543000345679000345769, 886543000458683000458863, 986543000345689000345869,
  877543000347587000348757, 977543000347579000347759, 887543000345887000348587, 997543000345979000345997,
  988543000345889000384589, 998543000349589000358499, 5555543005554553050555543, 7555543003554557004555753]

private theorem b345_1_ok : b345_1.all validRow = true := rfl

private def b345_2 : List ℕ := [
  8555543004555583004558553, 6655543004556653004565563, 7655543003455567003545567, 9655543003465559003554569,
  8755543003455857003458557, 9755543003455597003475559, 8855543004555883004585583, 9955543003459559003554959,
  6665543004565663004566563, 8665543004565863004566853, 9665543003456569003465659, 7765543003465577003545767]

private theorem b345_2_ok : b345_2.all validRow = true := rfl

private def b345_3 : List ℕ := [
  8765543003458657003465857, 9865543003458659003465859, 9965543003465599003469559, 7775543003475757003477557,
  9775543003475579003477559, 8875543003455887003588457, 9875543003455897003457859, 8885543004585883004885583,
  9985543003498559003584599, 9995543003455999003495959, 7666543003456667003465667, 8666543004665863004685663]

private theorem b345_3_ok : b345_3.all validRow = true := rfl

private def b345_4 : List ℕ := [
  7766543003456767003465677, 9766543003465697003466597, 8866543004566883004586863, 9866543003546689003564689,
  8776543003458677003476587, 9776543003456977003457967, 8876543003458687003468587, 9976543003456979003457969,
  9886543003456889003458869, 9986543003465899003465989, 7777543003457777003477757, 8777543003457787003475877]

private theorem b345_4_ok : b345_4.all validRow = true := rfl

private def b345_5 : List ℕ := [
  9877543003457789003457897, 9977543003457997003459779, 8887543003588847003845887, 9887543003458879003459887,
  9997543003457999003459997, 8888543004885883005848883, 9988543003485899003488599, 9998543003458999003459899]

private theorem b345_5_ok : b345_5.all validRow = true := rfl

private def b345 : CheckedBlock :=
  ⟨b345_0 ++ b345_1 ++ b345_2 ++ b345_3 ++ b345_4 ++ b345_5, by simp only [List.all_append, b345_0_ok, b345_1_ok, b345_2_ok, b345_3_ok, b345_4_ok, b345_5_ok, Bool.and_self]⟩

private def b346_0 : List ℕ := [
  666643000664663000666643, 766643000346667000366467, 966643000346669000364669, 876643000346867000364687,
  976643000349667000366479, 886643000468683000486683, 996643000346699000364699, 777643000374677000376477,
  877643000346877000374687, 987643000348769000364879, 997643000347969000349697, 888643000468883000864883]

private theorem b346_0_ok : b346_0.all validRow = true := rfl

private def b346_1 : List ℕ := [
  988643000386489000436889, 999643000394699000394969, 6666643004666663006646663, 7666643003466667003666647,
  9666643003466669004366669, 8766643003466867003468667, 9766643003466679003466769, 8866643004668683004866683,
  9966643003649669003669469, 7776643003674767003746767, 8776643003466787003468677, 9876643003467689003467869]

private theorem b346_1_ok : b346_1.all validRow = true := rfl

private def b346_2 : List ℕ := [
  9976643003469679003479669, 8886643004668883004688683, 9886643003486689003646889, 9996643003469969003649699,
  7777643003674777003677477, 9777643003467797003469777, 8877643003468877003478687, 9877643003468779003469877,
  8887643003488687003848687, 9987643003486979003486997, 9997643003467999003476999, 9888643003468889003688849]

private theorem b346_2_ok : b346_2.all validRow = true := rfl

private def b346_3 : List ℕ := [
  9988643003489869003648899, 9999643003649999003699499]

private theorem b346_3_ok : b346_3.all validRow = true := rfl

private def b346 : CheckedBlock :=
  ⟨b346_0 ++ b346_1 ++ b346_2 ++ b346_3, by simp only [List.all_append, b346_0_ok, b346_1_ok, b346_2_ok, b346_3_ok, Bool.and_self]⟩

private def b347_0 : List ℕ := [
  777743000377477000737747, 977743000347779000374797, 887743000347887000374887, 987743000347987000348779,
  888743000438887000748883, 998743000347899000347989, 999743000379499000439799, 8777743003747787003784777,
  9777743003477977003777479, 8877743003487787003488777, 9977743003479977003497779, 9887743003487987003748879]

private theorem b347_0_ok : b347_0.all validRow = true := rfl

private def b347_1 : List ℕ := [
  9987743003478997003479789, 8888743003488887003888847, 9888743003488879003488897, 9998743003479899003497899,
  9999743003479999003497999]

private theorem b347_1_ok : b347_1.all validRow = true := rfl

private def b347 : CheckedBlock :=
  ⟨b347_0 ++ b347_1, by simp only [List.all_append, b347_0_ok, b347_1_ok, Bool.and_self]⟩

private def b348_0 : List ℕ := [
  988843000348889000384889, 998843000348989000388499, 8888843088808483088884083, 9988843003849889003884899,
  9998843003488999003499889]

private theorem b348_0_ok : b348_0.all validRow = true := rfl

private def b348 : CheckedBlock := ⟨b348_0, b348_0_ok⟩

private def b349_0 : List ℕ := [
  999943000399499000949939, 9999943003499999003999949]

private theorem b349_0_ok : b349_0.all validRow = true := rfl

private def b349 : CheckedBlock := ⟨b349_0, b349_0_ok⟩

private def b355_0 : List ℕ := [
  555553005550553055005553, 655553000565553005055563, 855553000555853005508553, 955553000355559000555593,
  765553000365557000555637, 865553000555683000556583, 775553000535757000553757, 975553000357559000375559,
  885553000558583000585853, 985553000385559000535589, 666553000566563000566653, 766553000356567000365567]

private theorem b355_0_ok : b355_0.all validRow = true := rfl

private def b355_1 : List ℕ := [
  966553000355669000365569, 876553000355867000365587, 976553000355679000355697, 886553000556883000558683,
  996553000355969000356959, 777553000355777000375757, 877553000357587000375857, 987553000357859000358597,
  997553000355799000395597, 888553000585883005588083, 988553000358859000385589, 999553000359599000395959]

private theorem b355_1_ok : b355_1.all validRow = true := rfl

private def b355_2 : List ℕ := [
  6555553005555653060555553, 7555553003555557005555357, 9555553005535559005559553, 6655553005556653005566553,
  8655553005555863005558563, 9655553005355569005365559, 7755553003557557005355577, 8755553003555857003585557,
  9855553003555859005355589, 9955553003555599003559559, 7665553003565567005355667, 8665553005566853005585663]

private theorem b355_2_ok : b355_2.all validRow = true := rfl

private def b355_3 : List ℕ := [
  7765553003555677003555767, 9765553003555697003555967, 8865553005558863005568853, 9865553003586559005355689,
  8775553003555787003855757, 9775553003555779003555977, 8875553003558587003855857, 9975553003557599003559597,
  9885553003558589003585859, 9985553003595589003595859, 6666553005566663006566563, 7666553003655667003656657]

private theorem b355_3_ok : b355_3.all validRow = true := rfl

private def b355_4 : List ℕ := [
  9666553003556669003565669, 8766553003556687003565687, 9766553003556769003556967, 8866553005568683005588663,
  9966553003566599003659659, 7776553003565777003576577, 8776553003556877003557867, 9876553003556897003557689,
  9976553003556979003557699, 8886553005586883005588683, 9886553003558689003558869, 9996553003556999003595699]

private theorem b355_4_ok : b355_4.all validRow = true := rfl

private def b355_5 : List ℕ := [
  7777553003577577003757577, 9777553003557779003557797, 8877553003585787003587587, 9877553003557987003575987,
  8887553005538887005583887, 9987553003558979003559789, 9997553003557999003559799, 9888553003588589003588859,
  9988553003589589003598589, 9999553003559999003955999]

private theorem b355_5_ok : b355_5.all validRow = true := rfl

private def b355 : CheckedBlock :=
  ⟨b355_0 ++ b355_1 ++ b355_2 ++ b355_3 ++ b355_4 ++ b355_5, by simp only [List.all_append, b355_0_ok, b355_1_ok, b355_2_ok, b355_3_ok, b355_4_ok, b355_5_ok, Bool.and_self]⟩

private def b356_0 : List ℕ := [
  666653005660663006056663, 866653000656683000658663, 966653000365669000566639, 776653000357667000375667,
  876653000358667000536687, 986653000356869000358669, 996653000356969000365699, 777653000357677000357767,
  977653000356977000357967, 887653000356887000358867, 987653000357689000358697, 888653000588683000658883]

private theorem b356_0_ok : b356_0.all validRow = true := rfl

private def b356_1 : List ℕ := [
  998653000356989000359869, 999653000356999000369959, 6666653006566663006666563, 8666653006566863006686653,
  9666653003566669003656669, 7766653003665677003666757, 8766653003566687003566867, 9866653003566869003656689,
  9966653003656699003666599, 7776653003656777003657677, 9776653003566977003567769, 8876653003568867003586867]

private theorem b356_1_ok : b356_1.all validRow = true := rfl

private def b356_2 : List ℕ := [
  9876653003566789003566897, 8886653006588683006588863, 9986653003566989003569869, 9996653003669599003669959,
  8777653003586777003657877, 9777653003567797003576779, 8877653003568787003587687, 9977653003569977003577699,
  9887653003569887003586879, 9987653003567989003569789, 8888653005688883005868883, 9888653003586889003588869]

private theorem b356_2_ok : b356_2.all validRow = true := rfl

private def b356_3 : List ℕ := [
  9998653003589699003685999, 9999653003599969003699599]

private theorem b356_3_ok : b356_3.all validRow = true := rfl

private def b356 : CheckedBlock :=
  ⟨b356_0 ++ b356_1 ++ b356_2 ++ b356_3, by simp only [List.all_append, b356_0_ok, b356_1_ok, b356_2_ok, b356_3_ok, Bool.and_self]⟩

private def b357_0 : List ℕ := [
  877753000357787000375787, 977753000357779000357977, 887753000358877000385877, 997753000357997000375799,
  988753000358879000358987, 998753000357989000358979, 7777753003757777003775777, 8777753003577877003587777,
  9877753003577897003587797, 9977753003577799003577997, 8887753003588787003588877, 9887753003578879003587879]

private theorem b357_0_ok : b357_0.all validRow = true := rfl

private def b357_1 : List ℕ := [
  9997753003579799003599779, 8888753005838887005888873, 9988753003578989003587989, 9998753003597989003599879]

private theorem b357_1_ok : b357_1.all validRow = true := rfl

private def b357 : CheckedBlock :=
  ⟨b357_0 ++ b357_1, by simp only [List.all_append, b357_0_ok, b357_1_ok, Bool.and_self]⟩

private def b358_0 : List ℕ := [
  888853000858883000885883, 988853000388859000588389, 999853000358999000539899, 9888853003858889005988883,
  9988853003589889003885989, 9999853003599899003895999]

private theorem b358_0_ok : b358_0.all validRow = true := rfl

private def b358 : CheckedBlock := ⟨b358_0, b358_0_ok⟩

private def b359_0 : List ℕ := [
  999953000599399000599939, 9999953003999599005999993]

private theorem b359_0_ok : b359_0.all validRow = true := rfl

private def b359 : CheckedBlock := ⟨b359_0, b359_0_ok⟩

private def b366_0 : List ℕ := [
  766663000666637003660667, 866663000666683006668603, 776663000366677000666737, 976663000366697000366967,
  886663000686863000866683, 986663000366869000638669, 877663000366787000367687, 977663000376679000376769,
  887663000667883000668873, 997663000366997000367699, 988663000366889000368689, 998663000398669000638699]

private theorem b366_0_ok : b366_0.all validRow = true := rfl

private def b366_1 : List ℕ := [
  7666663006636667070666663, 8666663006666683006686663, 7766663003676667006367667, 9766663003667669006366697,
  8866663006666883006688663, 9866663006366869006386669, 8776663003666787003666877, 9776663003666797003667679,
  8876663003686867003688667, 9976663003666979003669769, 9886663003668869003866869, 9986663003668699003668969]

private theorem b366_1_ok : b366_1.all validRow = true := rfl

private def b366_2 : List ℕ := [
  7777663003776677003777667, 8777663003766787003767867, 9877663003667897003667987, 9977663003667997003677699,
  8887663003668887003886867, 9887663003668879003668897, 9997663003667999003676999, 8888663006886883006888683,
  9988663003668989003669889, 9998663003668999003669899]

private theorem b366_2_ok : b366_2.all validRow = true := rfl

private def b366 : CheckedBlock :=
  ⟨b366_0 ++ b366_1 ++ b366_2, by simp only [List.all_append, b366_0_ok, b366_1_ok, b366_2_ok, Bool.and_self]⟩

private def b367_0 : List ℕ := [
  777763000367777000677737, 877763000376787000377687, 987763000367789000367879, 997763000379679000397697,
  888763000386887000678883, 988763000367889000368789, 999763000369979000369997, 7777763006737777007736777,
  9777763003677977003697777, 8877763003678877003687787, 9877763003677789003677897, 8887763003678887003688787]

private theorem b367_0_ok : b367_0.all validRow = true := rfl

private def b367_1 : List ℕ := [
  9987763003678979003679789, 9997763003679799003697997, 9888763003688897003689887, 9988763003687989003698789,
  9999763003679999003799699]

private theorem b367_1_ok : b367_1.all validRow = true := rfl

private def b367 : CheckedBlock :=
  ⟨b367_0 ++ b367_1, by simp only [List.all_append, b367_0_ok, b367_1_ok, Bool.and_self]⟩

private def b368_0 : List ℕ := [
  888863000868883000888683, 998863000368899000386989, 999863000389699000398969, 8888863008886883088088683,
  9888863003886889006888389, 9998863003868999003869989, 9999863003698999003896999]

private theorem b368_0_ok : b368_0.all validRow = true := rfl

private def b368 : CheckedBlock := ⟨b368_0, b368_0_ok⟩

private def b377_0 : List ℕ := [
  777773000773777000777737, 977773000377779000379777, 887773000377887000388777, 987773000377789000378779,
  888773000787883000788387, 998773000378997000387799, 999773000377999000379979, 8777773007738777007773877,
  9777773003777779003977777, 8877773003777887003787877, 9977773003777799003777997, 9887773003777889003778897]

private theorem b377_0_ok : b377_0.all validRow = true := rfl

private def b377_1 : List ℕ := [
  9987773003777899003777989, 8888773007788883007887883, 9888773003877889003878879, 9998773003799897003877999,
  9999773003799799003977999]

private theorem b377_1_ok : b377_1.all validRow = true := rfl

private def b377 : CheckedBlock :=
  ⟨b377_0 ++ b377_1, by simp only [List.all_append, b377_0_ok, b377_1_ok, Bool.and_self]⟩

private def b378_0 : List ℕ := [
  988873000388789000388879, 998873000379889000389897, 8888873003888887007888883, 9988873003788989003789889,
  9998873003789899003879989]

private theorem b378_0_ok : b378_0.all validRow = true := rfl

private def b378 : CheckedBlock := ⟨b378_0, b378_0_ok⟩

private def b379_0 : List ℕ := [
  999973000379999000399979, 9999973003979999007999993]

private theorem b379_0_ok : b379_0.all validRow = true := rfl

private def b379 : CheckedBlock := ⟨b379_0, b379_0_ok⟩

private def b388_0 : List ℕ := [
  888883008808883008888083, 988883000838889000883889, 999883000389989000398989, 9888883003888889008888389,
  9988883003898889003988889, 9999883003899989003989989]

private theorem b388_0_ok : b388_0.all validRow = true := rfl

private def b388 : CheckedBlock := ⟨b388_0, b388_0_ok⟩

private def b389_0 : List ℕ := [
  999983000389999000399899, 9999983003998999008999993]

private theorem b389_0_ok : b389_0.all validRow = true := rfl

private def b389 : CheckedBlock := ⟨b389_0, b389_0_ok⟩

private def b444_0 : List ℕ := [
  944444000444449004044449, 754444000444547000445447, 764444000446447000464447, 964444000444469000444649,
  874444000444487000484447, 974444000447449004044479, 994444004044499004449409, 755444000444557000454547,
  955444000544549000545449, 965444000444569000445649, 775444000445477000445747, 875444000445847000454847]

private theorem b444_0_ok : b444_0.all validRow = true := rfl

private def b444_1 : List ℕ := [
  985444000444589000444859, 995444000445499000449459, 766444000446647000464467, 776444000444677000444767,
  976444000444967000464479, 986444000444869000486449, 877444000444877000474847, 977444000447749000474479,
  887444000444887000484487, 997444000444979000474499, 988444000484489000844489, 998444000489449000494849]

private theorem b444_1_ok : b444_1.all validRow = true := rfl

private def b444_2 : List ℕ := [
  7444444040444447044404447, 7544444004445447004454447, 9544444004444549004454449, 9644444004444469044644409,
  7744444004444747074444047, 8744444004444487004448447, 9844444004484449080444449, 9944444004444949004449449,
  9554444004445459004544549, 7654444004446457004464547, 7754444004445477004454477, 9754444004445479004447459]

private theorem b444_2_ok : b444_2.all validRow = true := rfl

private def b444_3 : List ℕ := [
  9854444004445849004544489, 7664444004446467004466447, 9664444004444669004464469, 8764444004468447004648447,
  9764444004444697004444967, 9964444004444969004446499, 7774444004447747007444477, 8774444004444787004444877,
  9874444004444789004448749, 9974444004444799004449479, 9884444004484849004884449, 9994444004944949004949449]

private theorem b444_3_ok : b444_3.all validRow = true := rfl

private def b444_4 : List ℕ := [
  7555444004445557004544557, 7655444004445657004454657, 9655444004445569004445659, 8755444004448557004455487,
  9755444004447559004454579, 9955444004449559004454599, 9665444004464569004466459, 7765444004445767004454767,
  8765444004448657004454687, 9865444004445869004454869, 9965444004449659004454699, 7775444004447757004457477]

private theorem b444_4_ok : b444_4.all validRow = true := rfl

private def b444_5 : List ℕ := [
  9775444004445797004454977, 8875444004454887004485487, 9875444004445879004447589, 9985444004449589004449859,
  9995444004594949004995449, 7666444004446667004644667, 7766444004446677004464767, 9766444004446679004446769,
  9866444004464689004468469, 8776444004446787004447687, 9776444004446977004447679, 8876444004446887004468487]

private theorem b444_5_ok : b444_5.all validRow = true := rfl

private def b444_6 : List ℕ := [
  9976444004446997004464799, 9886444004484869004486849, 9986444004446899004448699, 7777444004747747004774477,
  8777444004744787004747487, 9877444004447879004447987, 9977444004447997004479749, 8887444004488487004844887,
  9887444004447889004484789, 9997444004449799004449997, 9988444004448989004484899, 9998444004449899004494989]

private theorem b444_6_ok : b444_6.all validRow = true := rfl

private def b444 : CheckedBlock :=
  ⟨b444_0 ++ b444_1 ++ b444_2 ++ b444_3 ++ b444_4 ++ b444_5 ++ b444_6, by simp only [List.all_append, b444_0_ok, b444_1_ok, b444_2_ok, b444_3_ok, b444_4_ok, b444_5_ok, b444_6_ok, Bool.and_self]⟩

private def b445_0 : List ℕ := [
  955544000545549004054559, 765544000445567000445657, 775544000454577000457547, 975544000445597000449557,
  985544000445589000454859, 766544000446657000456647, 966544000446569000456649, 876544000464587000464857,
  976544000445769000445967, 996544000445699000445969, 777544000447757000454777, 877544000445877000458477]

private theorem b445_0_ok : b445_0.all validRow = true := rfl

private def b445_1 : List ℕ := [
  987544000445789000447859, 997544000445799000449759, 988544000448859000454889, 999544000449959000494959,
  7555544004545557004555547, 9555544004455559004554559, 9655544004455569004456559, 7755544004545577004554577,
  8755544004458557004485557, 9855544004545859004548559, 9955544004455959004545599, 7665544004455667004556467]

private theorem b445_1_ok : b445_1.all validRow = true := rfl

private def b445_2 : List ℕ := [
  7765544004457657004475567, 9765544004455769004455967, 9865544004456589004458569, 8775544004455877004457857,
  9775544004455779004455797, 8875544004485587004548857, 9975544004459597004459759, 9885544004485589004488559,
  9985544004458599004458959, 7666544004465667004564667, 9666544004466569004546669, 8766544004456867004458667]

private theorem b445_2_ok : b445_2.all validRow = true := rfl

private def b445_3 : List ℕ := [
  9766544004456679004456769, 9966544004459669004546699, 7776544004467577004476757, 8776544004456787004456877,
  9876544004456789004456897, 9976544004456799004456997, 9886544004456889004468859, 9996544004469599004496599,
  7777544004574777004577477, 9777544004457977004574797, 8877544004458877004478857, 9877544004457897004457987]

private theorem b445_3_ok : b445_3.all validRow = true := rfl

private def b445_4 : List ℕ := [
  8887544004458887004584887, 9987544004485799004485997, 9997544004459799004495979, 9888544004458889004884589,
  9988544004458899004488599, 9999544004594999004949599]

private theorem b445_4_ok : b445_4.all validRow = true := rfl

private def b445 : CheckedBlock :=
  ⟨b445_0 ++ b445_1 ++ b445_2 ++ b445_3 ++ b445_4, by simp only [List.all_append, b445_0_ok, b445_1_ok, b445_2_ok, b445_3_ok, b445_4_ok, Bool.and_self]⟩

private def b446_0 : List ℕ := [
  966644000466649000644669, 776644000446767000464767, 876644000448667000464687, 986644000644869000648649,
  996644000446969000464699, 777644000447677000464777, 977644000449677000449767, 887644000448687000448867,
  987644000448697000448769, 998644000448969000449689, 999644000449699000464999, 9666644004664669006446669]

private theorem b446_0_ok : b446_0.all validRow = true := rfl

private def b446_1 : List ℕ := [
  7766644004647667004667647, 8766644004466867004664687, 9866644004866469004866649, 9966644004496669004666499,
  7776644004467677004467767, 9776644004466779004469677, 8876644004468687004488667, 9876644004466789004466879,
  9986644004466989004469869, 9996644004669949004694699, 8777644004468777004486777, 9777644004467779004476779]

private theorem b446_1_ok : b446_1.all validRow = true := rfl

private def b446_2 : List ℕ := [
  8877644004467887004468787, 9977644004467979004467997, 9887644004468879004478869, 9987644004468979004469879,
  9888644004468889004488689, 9998644004469989004499689, 9999644004499969004694999]

private theorem b446_2_ok : b446_2.all validRow = true := rfl

private def b446 : CheckedBlock :=
  ⟨b446_0 ++ b446_1 ++ b446_2, by simp only [List.all_append, b446_0_ok, b446_1_ok, b446_2_ok, Bool.and_self]⟩

private def b447_0 : List ℕ := [
  877744000447877000474787, 977744000447779000474779, 887744000484787000748487, 997744000449797000479497,
  988744000448879000484987, 998744000448997000449879, 7777744007447777007747477, 8777744004478777004774877,
  9877744004477789004478779, 9977744004747997004749779, 8887744004487887004784887, 9887744004478879004478987]

private theorem b447_0_ok : b447_0.all validRow = true := rfl

private def b447_1 : List ℕ := [
  9997744004479799004497799, 8888744004888487008848487, 9988744004478899004478989, 9998744004479989004489799]

private theorem b447_1_ok : b447_1.all validRow = true := rfl

private def b447 : CheckedBlock :=
  ⟨b447_0 ++ b447_1, by simp only [List.all_append, b447_0_ok, b447_1_ok, Bool.and_self]⟩

private def b448_0 : List ℕ := [
  988844000848489000848849, 999844000448999000449989, 9888844004848889004884889, 9988844004884989004894889,
  9999844004489999004894999]

private theorem b448_0_ok : b448_0.all validRow = true := rfl

private def b448 : CheckedBlock := ⟨b448_0, b448_0_ok⟩

private def b449_0 : List ℕ := [
  999944000994949004094999, 9999944004999949009494999]

private theorem b449_0_ok : b449_0.all validRow = true := rfl

private def b449 : CheckedBlock := ⟨b449_0, b449_0_ok⟩

private def b455_0 : List ℕ := [
  755554000455557005455057, 765554000456557000655547, 965554000455659000456559, 875554000548557000555487,
  975554000455579000455597, 995554000455599000495559, 966554000465659000546569, 776554000467557000547567,
  876554000455687000456587, 986554000458569000486559, 996554000455969000456959, 777554000457757000477557]

private theorem b455_0_ok : b455_0.all validRow = true := rfl

private def b455_1 : List ℕ := [
  977554000455977000475597, 887554000485587000554887, 987554000455789000458957, 998554000455899000455989,
  999554000455999000495959, 9555554004555559055550459, 7655554004556557005456557, 7755554004557557004755557,
  9755554004555597004557559, 9855554004855559005455859, 7665554004655657005565467, 9665554004655659005456569]

private theorem b455_1_ok : b455_1.all validRow = true := rfl

private def b455_2 : List ℕ := [
  8765554004555867004558657, 9765554004556579004556759, 9965554004565599005465599, 7775554004557577004557757,
  8775554004557857004585577, 9875554004555897004559857, 9975554004555997004557599, 9885554004588559004858559,
  9995554004595599005459599, 9666554004565669004666559, 7766554004556767004565677, 8766554004568567004568657]

private theorem b455_2_ok : b455_2.all validRow = true := rfl

private def b455_3 : List ℕ := [
  9866554004556689004566589, 9966554004559669004569569, 7776554004556777004557677, 9776554004556779004559767,
  8876554004558867004585687, 9876554004556897004557689, 9986554004556989004559869, 9996554004556999004559969,
  8777554004575877004587757, 9777554004557977004559777, 8877554004578857004585877, 9977554004557997004575799]

private theorem b455_3_ok : b455_3.all validRow = true := rfl

private def b455_4 : List ℕ := [
  9887554004559887004578589, 9987554004559879004579859, 9888554004558889004858859, 9998554004558999004895959,
  9999554004955999004959959]

private theorem b455_4_ok : b455_4.all validRow = true := rfl

private def b455 : CheckedBlock :=
  ⟨b455_0 ++ b455_1 ++ b455_2 ++ b455_3 ++ b455_4, by simp only [List.all_append, b455_0_ok, b455_1_ok, b455_2_ok, b455_3_ok, b455_4_ok, Bool.and_self]⟩

private def b456_0 : List ℕ := [
  766654000466567000564667, 776654000456767000467657, 976654000456679000456697, 986654000458669000466859,
  877654000456877000457687, 977654000457679000457697, 887654000465887000488567, 997654000456979000465799,
  988654000468859000485689, 998654000456899000465989, 7666654005466667005666467, 7766654004566767004576667]

private theorem b456_0_ok : b456_0.all validRow = true := rfl

private def b456_1 : List ℕ := [
  9766654004567669004569667, 9866654004566689004566869, 8776654004567867004568677, 9776654004566797004566977,
  8876654004588667004656887, 9976654004566979004566997, 9886654004586689004588669, 9986654004568969004586969,
  7777654004757677004767757, 8777654004568777004578767, 9877654004567987004576879, 9977654004569779004569797]

private theorem b456_1_ok : b456_1.all validRow = true := rfl

private def b456_2 : List ℕ := [
  8887654004685887004868587, 9887654004576889004578869, 9997654004596979004596997, 9988654004568899004568989,
  9998654004659899004695989]

private theorem b456_2_ok : b456_2.all validRow = true := rfl

private def b456 : CheckedBlock :=
  ⟨b456_0 ++ b456_1 ++ b456_2, by simp only [List.all_append, b456_0_ok, b456_1_ok, b456_2_ok, Bool.and_self]⟩

private def b457_0 : List ℕ := [
  777754000475777000477577, 877754000475877000477857, 987754000457789000457987, 997754000457799000457979,
  888754000848857000884857, 988754000457889000458789, 999754000479599000495799, 7777754004757777005477777,
  9777754004577779004577977, 8877754004577887004757887, 9877754004577789004579787, 8887754004875887004887587]

private theorem b457_0_ok : b457_0.all validRow = true := rfl

private def b457_1 : List ℕ := [
  9987754004579879004587997, 9997754004579979004599797, 9888754004588789004588879, 9988754004578989004588979,
  9999754004599799004979599]

private theorem b457_1_ok : b457_1.all validRow = true := rfl

private def b457 : CheckedBlock :=
  ⟨b457_0 ++ b457_1, by simp only [List.all_append, b457_0_ok, b457_1_ok, Bool.and_self]⟩

private def b458_0 : List ℕ := [
  998854000485899000488959, 999854000489959000495899, 9888854004588889004885889, 9998854004598899004885999,
  9999854004589999004598999]

private theorem b458_0_ok : b458_0.all validRow = true := rfl

private def b458 : CheckedBlock := ⟨b458_0, b458_0_ok⟩

private def b466_0 : List ℕ := [
  766664000664667000666467, 966664000646669000664669, 876664000468667000486667, 976664000467669000664679,
  996664000496669000669649, 777664000466777000664777, 877664000466787000467867, 987664000466897000467689,
  997664000466997000467699, 988664000468869000486869, 999664000469969000499669, 7666664004666667006664667]

private theorem b466_0_ok : b466_0.all validRow = true := rfl

private def b466_1 : List ℕ := [
  9666664006646669066666049, 8766664004666867006468667, 9766664004666679004666967, 9966664006466969006646699,
  7776664004666777004676767, 8776664004666877004667687, 9876664004668679004686697, 9976664004666979004666997,
  9886664004666889004688669, 9996664006469699006946969, 7777664004667777004677677, 9777664004667797004676779]

private theorem b466_1_ok : b466_1.all validRow = true := rfl

private def b466_2 : List ℕ := [
  8877664004668787004668877, 9877664004668779004678679, 8887664004688867004868687, 9987664004667989004668799,
  9997664004669799004669979, 9888664004868869004886689, 9988664004668899004686989, 9999664004696999004699969]

private theorem b466_2_ok : b466_2.all validRow = true := rfl

private def b466 : CheckedBlock :=
  ⟨b466_0 ++ b466_1 ++ b466_2, by simp only [List.all_append, b466_0_ok, b466_1_ok, b466_2_ok, Bool.and_self]⟩

private def b467_0 : List ℕ := [
  777764000477677000477767, 977764000467977000476977, 887764000476887000687847, 987764000467879000467897,
  888764000468887000488687, 998764000467899000469879, 999764000469979000496997, 8777764004677877004678777,
  9777764004677779004767779, 8877764004688777004768877, 9977764004697977004767799, 9887764004677889004688977]

private theorem b467_0_ok : b467_0.all validRow = true := rfl

private def b467_1 : List ℕ := [
  9987764004677899004677989, 8888764004888687004888867, 9888764004688897004788869, 9998764004687999004789969,
  9999764004679999004699997]

private theorem b467_1_ok : b467_1.all validRow = true := rfl

private def b467 : CheckedBlock :=
  ⟨b467_0 ++ b467_1, by simp only [List.all_append, b467_0_ok, b467_1_ok, Bool.and_self]⟩

private def b468_0 : List ℕ := [
  988864000468889000488689, 998864000468899000489689, 9988864004869889004886899, 9998864004698989004868999]

private theorem b468_0_ok : b468_0.all validRow = true := rfl

private def b468 : CheckedBlock := ⟨b468_0, b468_0_ok⟩

private def b469_0 : List ℕ := [
  999964000496999000499969, 9999964009946999009996949]

private theorem b469_0_ok : b469_0.all validRow = true := rfl

private def b469 : CheckedBlock := ⟨b469_0, b469_0_ok⟩

private def b477_0 : List ℕ := [
  877774000748777000787477, 977774000477797000477977, 887774000478787000748877, 997774000479797000497977,
  988774000478879000478897, 998774000477899000479879, 7777774007477777007774777, 8777774004778777007477787,
  9877774004777789004779877, 9977774004779779004799777, 8887774007848787007848877, 9887774004787789004787879]

private theorem b477_0_ok : b477_0.all validRow = true := rfl

private def b477_1 : List ℕ := [
  9997774004779799004779979, 8888774004788887007884887, 9988774004779889004789789, 9998774004779989004799897]

private theorem b477_1_ok : b477_1.all validRow = true := rfl

private def b477 : CheckedBlock :=
  ⟨b477_0 ++ b477_1, by simp only [List.all_append, b477_0_ok, b477_1_ok, Bool.and_self]⟩

private def b478_0 : List ℕ := [
  888874004888087008488087, 988874000487889000488879, 999874000478999000489799, 9888874004878889007848889,
  9988874004788989004798889, 9999874004789999004798999]

private theorem b478_0_ok : b478_0.all validRow = true := rfl

private def b478 : CheckedBlock := ⟨b478_0, b478_0_ok⟩

private def b479_0 : List ℕ := [
  999974000497999000499979, 9999974004799999004979999]

private theorem b479_0_ok : b479_0.all validRow = true := rfl

private def b479 : CheckedBlock := ⟨b479_0, b479_0_ok⟩

private def b488_0 : List ℕ := [
  998884000884899000888499, 999884000489989000498989, 9888884004888889008888489, 9998884004888999008498989,
  9999884004998989004999889]

private theorem b488_0_ok : b488_0.all validRow = true := rfl

private def b488 : CheckedBlock := ⟨b488_0, b488_0_ok⟩

private def b499_0 : List ℕ := [
  999994000999499009099949, 9999994004999999099490999]

private theorem b499_0_ok : b499_0.all validRow = true := rfl

private def b499 : CheckedBlock := ⟨b499_0, b499_0_ok⟩

private def b555_0 : List ℕ := [
  755555000555557005550557, 955555005055559005555059, 965555000556559000565559, 775555000575557005550577,
  875555000555857005555807, 985555000555589005055859, 995555005505959005595059, 766555000565567000566557,
  776555000555677000555767, 976555000555697000555967, 986555000556859000565589, 877555000557857000558757]

private theorem b555_0_ok : b555_0.all validRow = true := rfl

private def b555_1 : List ℕ := [
  977555000557759000559577, 887555000558587000585587, 997555000559597000575959, 988555005058589005085589,
  998555000558599000559859, 7555555055505557055550557, 7655555005555567005556557, 9655555005556559065055559,
  8755555005558557005855557, 9755555005755559095555507, 9955555005595559095055559, 9665555005556659005566559]

private theorem b555_1_ok : b555_1.all validRow = true := rfl

private def b555_2 : List ℕ := [
  7765555005555677005556757, 8765555005658557005685557, 9865555005555689005558569, 9965555005555699005556959,
  7775555005555777005557757, 9775555005557579005559577, 8875555005855587008555587, 9875555005555897005558957,
  9985555005555989005558599, 9995555005595599005955959, 7666555005556667005565667, 7766555005567567005576657]

private theorem b555_2_ok : b555_2.all validRow = true := rfl

private def b555_3 : List ℕ := [
  9766555005556769005565697, 9866555005558669005586569, 8776555005556877005587567, 9776555005567579005569757,
  8876555005558687005558867, 9976555005557969005565979, 9886555005558689005568859, 9986555005558699005569589,
  7777555005575777005577577, 8777555005557787005578577, 9877555005557987005558977, 9977555005577959005579579]

private theorem b555_3_ok : b555_3.all validRow = true := rfl

private def b555_4 : List ℕ := [
  8887555005588857005855887, 9887555005557889005558879, 9997555005557999005559979, 9988555005559889005585989,
  9998555005558999005589959]

private theorem b555_4_ok : b555_4.all validRow = true := rfl

private def b555 : CheckedBlock :=
  ⟨b555_0 ++ b555_1 ++ b555_2 ++ b555_3 ++ b555_4, by simp only [List.all_append, b555_0_ok, b555_1_ok, b555_2_ok, b555_3_ok, b555_4_ok, Bool.and_self]⟩

private def b556_0 : List ℕ := [
  766655000565667000566567, 966655000566659000665569, 876655000556687000556867, 976655000556679000556697,
  996655000569659000596569, 777655000575677000576577, 877655000565787000567857, 987655000556789000556987,
  997655000556799000559679, 988655000558869000565889, 999655000556999000569599, 7666655006566657006655667]

private theorem b556_0_ok : b556_0.all validRow = true := rfl

private def b556_1 : List ℕ := [
  9666655005566669006656569, 8766655005665687006566587, 9766655005566697005567669, 9966655005566969005656969,
  7776655005566777005657767, 8776655005566787005567867, 9876655005566879005566987, 9976655005566997005576699,
  9886655005658869005685689, 9996655005599669005656999, 7777655005576777005757767, 9777655005577679005577769]

private theorem b556_1_ok : b556_1.all validRow = true := rfl

private def b556_2 : List ℕ := [
  8877655005576887005586787, 9877655005567987005568977, 8887655005685887005858687, 9987655005567899005568799,
  9997655005569799005569997, 9888655005658889005858689, 9988655005588969005598689, 9999655005596999005699599]

private theorem b556_2_ok : b556_2.all validRow = true := rfl

private def b556 : CheckedBlock :=
  ⟨b556_0 ++ b556_1 ++ b556_2, by simp only [List.all_append, b556_0_ok, b556_1_ok, b556_2_ok, Bool.and_self]⟩

private def b557_0 : List ℕ := [
  777755000575777000577757, 977755000557779000559777, 887755000558787000578587, 987755000557789000557987,
  888755000855887000888557, 998755000557899000558979, 999755000559799000597599, 8777755005777857005778757,
  9777755005577797005577977, 8877755005877587005885777, 9977755005577997005597797, 9887755005578987005587789]

private theorem b557_0_ok : b557_0.all validRow = true := rfl

private def b557_1 : List ℕ := [
  9987755005579789005579879, 8888755008558887008855887, 9888755005587889005588789, 9998755005598979005598997,
  9999755005599799005959799]

private theorem b557_1_ok : b557_1.all validRow = true := rfl

private def b557 : CheckedBlock :=
  ⟨b557_0 ++ b557_1, by simp only [List.all_append, b557_0_ok, b557_1_ok, Bool.and_self]⟩

private def b558_0 : List ℕ := [
  988855000585889000855889, 998855000585899000585989, 9988855005598889005898859, 9998855005859989005889959]

private theorem b558_0_ok : b558_0.all validRow = true := rfl

private def b558 : CheckedBlock := ⟨b558_0, b558_0_ok⟩

private def b559_0 : List ℕ := [
  999955000599959000995959, 9999955005599999005995999]

private theorem b559_0_ok : b559_0.all validRow = true := rfl

private def b559 : CheckedBlock := ⟨b559_0, b559_0_ok⟩

private def b566_0 : List ℕ := [
  966665006056669006066659, 776665000566677000566767, 876665000586667000656687, 986665000568669000685669,
  996665000596669000659669, 777665000567767000576677, 977665000566977000576769, 887665000588667000688657,
  987665000566879000566987, 998665000568699000569869, 999665000566999000956699, 9666665006665669066666059]

private theorem b566_0_ok : b566_0.all validRow = true := rfl

private def b566_1 : List ℕ := [
  7766665005666677005666767, 8766665006658667006668567, 9866665005686669006566869, 9966665005966669006566969,
  7776665005666777005676767, 9776665005667679005667769, 8876665005666887005668687, 9876665005666789005666987,
  9986665005668699005866699, 9996665005669969005699669, 8777665005676787005678767, 9777665005669777005679677]

private theorem b566_1_ok : b566_1.all validRow = true := rfl

private def b566_2 : List ℕ := [
  8877665005676887005687687, 9977665005667997005669977, 9887665005676889005688679, 9987665005667989005668997,
  9888665005688689005868869, 9998665005686999005896699, 9999665005966999006569999]

private theorem b566_2_ok : b566_2.all validRow = true := rfl

private def b566 : CheckedBlock :=
  ⟨b566_0 ++ b566_1 ++ b566_2, by simp only [List.all_append, b566_0_ok, b566_1_ok, b566_2_ok, Bool.and_self]⟩

private def b567_0 : List ℕ := [
  877765000567877000576787, 977765000567779000576977, 887765000568787000568877, 997765000567979000567997,
  988765000568987000569887, 998765000567899000568979, 7777765005777677007577677, 8777765005767877005776877,
  9877765005677897005678779, 9977765005679977005767997, 8887765005687887005768887, 9887765005678789005689787]

private theorem b567_0_ok : b567_0.all validRow = true := rfl

private def b567_1 : List ℕ := [
  9997765005679979005767999, 8888765005688887005886887, 9988765005678899005678989, 9998765005679899005687999]

private theorem b567_1_ok : b567_1.all validRow = true := rfl

private def b567 : CheckedBlock :=
  ⟨b567_0 ++ b567_1, by simp only [List.all_append, b567_0_ok, b567_1_ok, Bool.and_self]⟩

private def b568_0 : List ℕ := [
  988865000865889000885869, 999865000568999000596899, 9888865005886889006885889, 9988865005688899005688989,
  9999865005699899005699989]

private theorem b568_0_ok : b568_0.all validRow = true := rfl

private def b568 : CheckedBlock := ⟨b568_0, b568_0_ok⟩

private def b569_0 : List ℕ := [
  999965000599699000659999, 9999965005999699006959999]

private theorem b569_0_ok : b569_0.all validRow = true := rfl

private def b569 : CheckedBlock := ⟨b569_0, b569_0_ok⟩

private def b577_0 : List ℕ := [
  777775000775777005077777, 877775000578777000775787, 987775000577879000577897, 997775000577799000577979,
  888775000587887000588877, 988775000578789000587789, 999775000597997000599779, 7777775007577777077707757,
  9777775005777797007757779, 8877775005777887007578877, 9877775005777789005777987, 8887775005778887005878877]

private theorem b577_0_ok : b577_0.all validRow = true := rfl

private def b577_1 : List ℕ := [
  9987775005789779005877979, 9997775005779799005799977, 9888775005787889005788897, 9988775005798987005878799,
  9999775005779999005799799]

private theorem b577_1_ok : b577_1.all validRow = true := rfl

private def b577 : CheckedBlock :=
  ⟨b577_0 ++ b577_1, by simp only [List.all_append, b577_0_ok, b577_1_ok, Bool.and_self]⟩

private def b578_0 : List ℕ := [
  888875000888857005088887, 998875000587989000597889, 999875000578999000587999, 8888875005888887088808857,
  9888875005889887007858889, 9998875005789899005889979, 9999875005789999005899979]

private theorem b578_0_ok : b578_0.all validRow = true := rfl

private def b578 : CheckedBlock := ⟨b578_0, b578_0_ok⟩

private def b588_0 : List ℕ := [
  988885000885889005888089, 998885000858899000858989, 9988885005888899005889889, 9998885005888999005898989]

private theorem b588_0_ok : b588_0.all validRow = true := rfl

private def b588 : CheckedBlock := ⟨b588_0, b588_0_ok⟩

private def b589_0 : List ℕ := [
  999985000598999000599899, 9999985005989999008959999]

private theorem b589_0_ok : b589_0.all validRow = true := rfl

private def b589 : CheckedBlock := ⟨b589_0, b589_0_ok⟩

private def b599_0 : List ℕ := [
  999995000599999000999599, 9999995090999959099999509]

private theorem b599_0_ok : b599_0.all validRow = true := rfl

private def b599 : CheckedBlock := ⟨b599_0, b599_0_ok⟩

private def b666_0 : List ℕ := [
  766666000666667060066667, 776666006660677006667607, 976666000666697000666769, 986666000686669006066869,
  877666000667687000667867, 977666000667697000667769, 887666000668687000668867, 997666000666979000667699,
  988666000666889000668869, 998666000666989000668699, 7666666060666667066606667, 7766666006676667006766667]

private theorem b666_0_ok : b666_0.all validRow = true := rfl

private def b666_1 : List ℕ := [
  9766666006666679006666769, 9866666006666689060866669, 8776666006667867006678667, 9776666006666797006666977,
  8876666006668687008866667, 9976666006669697006669769, 9886666008686669088066669, 9986666006668699006668969,
  7777666006676777006677677, 8777666006678767006686777, 9877666006667897006669877, 9977666006667979006676979]

private theorem b666_1_ok : b666_1.all validRow = true := rfl

private def b666_2 : List ℕ := [
  8887666006668887006866887, 9887666006667889006668789, 9997666006696799006769699, 9988666006668899006669889,
  9998666006689699006869699]

private theorem b666_2_ok : b666_2.all validRow = true := rfl

private def b666 : CheckedBlock :=
  ⟨b666_0 ++ b666_1 ++ b666_2, by simp only [List.all_append, b666_0_ok, b666_1_ok, b666_2_ok, Bool.and_self]⟩

private def b667_0 : List ℕ := [
  777766000677767000767677, 877766000677687000678767, 987766000667987000669787, 997766000676979000697967,
  888766000688867000868867, 988766000668879000669887, 999766000667999000679699, 7777766006677777007766777,
  9777766006767797006767977, 8877766006677887006678877, 9877766006677789006677897, 8887766006768887006786887]

private theorem b667_0_ok : b667_0.all validRow = true := rfl

private def b667_1 : List ℕ := [
  9987766006678799006678979, 9997766006679979006697799, 9888766006688789006768889, 9988766006698897006698987,
  9999766006679999006799699]

private theorem b667_1_ok : b667_1.all validRow = true := rfl

private def b667 : CheckedBlock :=
  ⟨b667_0 ++ b667_1, by simp only [List.all_append, b667_0_ok, b667_1_ok, Bool.and_self]⟩

private def b668_0 : List ℕ := [
  998866000668989000686989, 999866000668999000669989, 9888866006868889008668889, 9998866006688999006689989,
  9999866006689999006896999]

private theorem b668_0_ok : b668_0.all validRow = true := rfl

private def b668 : CheckedBlock := ⟨b668_0, b668_0_ok⟩

private def b677_0 : List ℕ := [
  777776000777677006777077, 977776000677779000776977, 887776000687787000688777, 987776000678779000687779,
  888776000786887000788687, 998776000679879000679897, 999776000697979000769799, 8777776006778777007677877,
  9777776006779777007677797, 8877776006788777006878777, 9977776006977797007677799, 9887776006877789006878797]

private theorem b677_0_ok : b677_0.all validRow = true := rfl

private def b677_1 : List ℕ := [
  9987776006777989006778799, 8888776006888877007688887, 9888776006787889006788879, 9998776006879997006899779,
  9999776006779999006799799]

private theorem b677_1_ok : b677_1.all validRow = true := rfl

private def b677 : CheckedBlock :=
  ⟨b677_0 ++ b677_1, by simp only [List.all_append, b677_0_ok, b677_1_ok, Bool.and_self]⟩

private def b678_0 : List ℕ := [
  988876000786889000788869, 998876000678989000688799, 8888876008868887088880867, 9988876006788989006879889,
  9998876006799889006889997]

private theorem b678_0_ok : b678_0.all validRow = true := rfl

private def b678 : CheckedBlock := ⟨b678_0, b678_0_ok⟩

private def b679_0 : List ℕ := [
  999976000679999000697999, 9999976006799999006999799]

private theorem b679_0_ok : b679_0.all validRow = true := rfl

private def b679 : CheckedBlock := ⟨b679_0, b679_0_ok⟩

private def b688_0 : List ℕ := [
  988886000688889000888689, 999886000688999000698899, 9888886008868889088608889, 9988886006888989008698889,
  9999886006899899006899989]

private theorem b688_0_ok : b688_0.all validRow = true := rfl

private def b688 : CheckedBlock := ⟨b688_0, b688_0_ok⟩

private def b689_0 : List ℕ := [
  999986000969989000996899, 9999986006999899006999989]

private theorem b689_0_ok : b689_0.all validRow = true := rfl

private def b689 : CheckedBlock := ⟨b689_0, b689_0_ok⟩

private def b777_0 : List ℕ := [
  877777000777787000777877, 977777000777977007707779, 887777000878777007788707, 997777000777979000779797,
  988777000778879000779887, 998777000777989000778979, 8777777007778777007877777, 9877777007777879007778779,
  9977777007777997007977779, 8887777007788787007878877, 9887777007779887007787987, 9997777007779979007779997]

private theorem b777_0_ok : b777_0.all validRow = true := rfl

private def b777_1 : List ℕ := [
  8888777007878887007888877, 9988777007788997007789879, 9998777007787999007789979]

private theorem b777_1_ok : b777_1.all validRow = true := rfl

private def b777 : CheckedBlock :=
  ⟨b777_0 ++ b777_1, by simp only [List.all_append, b777_0_ok, b777_1_ok, Bool.and_self]⟩

private def b778_0 : List ℕ := [
  888877008087887008088877, 988877000788789000788897, 999877000779899000787999, 9888877007788889007887889,
  9988877007878989007887989, 9999877007879999007897999]

private theorem b778_0_ok : b778_0.all validRow = true := rfl

private def b778 : CheckedBlock := ⟨b778_0, b778_0_ok⟩

private def b779_0 : List ℕ := [
  999977000799979007097999, 9999977007799999009797999]

private theorem b779_0_ok : b779_0.all validRow = true := rfl

private def b779 : CheckedBlock := ⟨b779_0, b779_0_ok⟩

private def b788_0 : List ℕ := [
  888887000888887080808887, 998887000878989000887989, 999887000788999000889997, 8888887808088887880888087,
  9888887008898887008988887, 9998887007888999007898899, 9999887007899989008789999]

private theorem b788_0_ok : b788_0.all validRow = true := rfl

private def b788 : CheckedBlock := ⟨b788_0, b788_0_ok⟩

private def b799_0 : List ℕ := [
  999997000799999000999979, 9999997099999079099990799]

private theorem b799_0_ok : b799_0.all validRow = true := rfl

private def b799 : CheckedBlock := ⟨b799_0, b799_0_ok⟩

private def b888_0 : List ℕ := [
  988888008880889080880889, 998888000888989000898889, 9988888008888989008889889, 9998888008988989008998889]

private theorem b888_0_ok : b888_0.all validRow = true := rfl

private def b888 : CheckedBlock := ⟨b888_0, b888_0_ok⟩

private def b889_0 : List ℕ := [
  999988000998989008899909, 9999988008989999008999899]

private theorem b889_0_ok : b889_0.all validRow = true := rfl

private def b889 : CheckedBlock := ⟨b889_0, b889_0_ok⟩

private def b899_0 : List ℕ := [
  999998000989999008099999, 9999998009899999090999989]

private theorem b899_0_ok : b899_0.all validRow = true := rfl

private def b899 : CheckedBlock := ⟨b899_0, b899_0_ok⟩

private def orderedSuffix : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, m => (List.range 10).flatMap fun d =>
      if m ≤ d then (orderedSuffix n d).map (fun l => d::l) else []

private def keys (a b c : ℕ) : List ℕ :=
  (((orderedSuffix 3 c ++ orderedSuffix 4 c).map (fun l => a::b::c::l)).filter allowed).map
    (Nat.ofDigits 10)

private def covers (a b c : Fin 10) : Prop :=
  0 < a.val → a ≤ b → b ≤ c →
    ∃ block : CheckedBlock, block.rows.map rowKey = keys a.val b.val c.val




set_option maxRecDepth 32768 in
private theorem covers111 : b111.rows.map rowKey = keys 1 1 1 := rfl
set_option maxRecDepth 32768 in
private theorem covers112 : b112.rows.map rowKey = keys 1 1 2 := rfl
set_option maxRecDepth 32768 in
private theorem covers113 : b113.rows.map rowKey = keys 1 1 3 := rfl
set_option maxRecDepth 32768 in
private theorem covers114 : b114.rows.map rowKey = keys 1 1 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers115 : b115.rows.map rowKey = keys 1 1 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers116 : b116.rows.map rowKey = keys 1 1 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers117 : b117.rows.map rowKey = keys 1 1 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers118 : b118.rows.map rowKey = keys 1 1 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers119 : b119.rows.map rowKey = keys 1 1 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers122 : b122.rows.map rowKey = keys 1 2 2 := rfl
set_option maxRecDepth 32768 in
private theorem covers123 : b123.rows.map rowKey = keys 1 2 3 := rfl
set_option maxRecDepth 32768 in
private theorem covers124 : b124.rows.map rowKey = keys 1 2 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers125 : b125.rows.map rowKey = keys 1 2 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers126 : b126.rows.map rowKey = keys 1 2 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers127 : b127.rows.map rowKey = keys 1 2 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers128 : b128.rows.map rowKey = keys 1 2 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers129 : emptyBlock.rows.map rowKey = keys 1 2 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers133 : b133.rows.map rowKey = keys 1 3 3 := rfl
set_option maxRecDepth 32768 in
private theorem covers134 : b134.rows.map rowKey = keys 1 3 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers135 : b135.rows.map rowKey = keys 1 3 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers136 : b136.rows.map rowKey = keys 1 3 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers137 : b137.rows.map rowKey = keys 1 3 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers138 : b138.rows.map rowKey = keys 1 3 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers139 : b139.rows.map rowKey = keys 1 3 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers144 : b144.rows.map rowKey = keys 1 4 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers145 : b145.rows.map rowKey = keys 1 4 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers146 : b146.rows.map rowKey = keys 1 4 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers147 : b147.rows.map rowKey = keys 1 4 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers148 : b148.rows.map rowKey = keys 1 4 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers149 : b149.rows.map rowKey = keys 1 4 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers155 : b155.rows.map rowKey = keys 1 5 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers156 : b156.rows.map rowKey = keys 1 5 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers157 : b157.rows.map rowKey = keys 1 5 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers158 : b158.rows.map rowKey = keys 1 5 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers159 : emptyBlock.rows.map rowKey = keys 1 5 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers166 : b166.rows.map rowKey = keys 1 6 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers167 : b167.rows.map rowKey = keys 1 6 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers168 : b168.rows.map rowKey = keys 1 6 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers169 : b169.rows.map rowKey = keys 1 6 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers177 : b177.rows.map rowKey = keys 1 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers178 : b178.rows.map rowKey = keys 1 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers179 : b179.rows.map rowKey = keys 1 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers188 : b188.rows.map rowKey = keys 1 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers189 : emptyBlock.rows.map rowKey = keys 1 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers199 : b199.rows.map rowKey = keys 1 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers222 : b222.rows.map rowKey = keys 2 2 2 := rfl
set_option maxRecDepth 32768 in
private theorem covers223 : b223.rows.map rowKey = keys 2 2 3 := rfl
set_option maxRecDepth 32768 in
private theorem covers224 : b224.rows.map rowKey = keys 2 2 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers225 : b225.rows.map rowKey = keys 2 2 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers226 : b226.rows.map rowKey = keys 2 2 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers227 : b227.rows.map rowKey = keys 2 2 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers228 : b228.rows.map rowKey = keys 2 2 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers229 : b229.rows.map rowKey = keys 2 2 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers233 : b233.rows.map rowKey = keys 2 3 3 := rfl
set_option maxRecDepth 32768 in
private theorem covers234 : b234.rows.map rowKey = keys 2 3 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers235 : b235.rows.map rowKey = keys 2 3 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers236 : b236.rows.map rowKey = keys 2 3 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers237 : b237.rows.map rowKey = keys 2 3 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers238 : b238.rows.map rowKey = keys 2 3 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers239 : b239.rows.map rowKey = keys 2 3 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers244 : b244.rows.map rowKey = keys 2 4 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers245 : b245.rows.map rowKey = keys 2 4 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers246 : b246.rows.map rowKey = keys 2 4 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers247 : b247.rows.map rowKey = keys 2 4 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers248 : b248.rows.map rowKey = keys 2 4 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers249 : emptyBlock.rows.map rowKey = keys 2 4 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers255 : b255.rows.map rowKey = keys 2 5 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers256 : b256.rows.map rowKey = keys 2 5 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers257 : b257.rows.map rowKey = keys 2 5 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers258 : b258.rows.map rowKey = keys 2 5 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers259 : b259.rows.map rowKey = keys 2 5 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers266 : b266.rows.map rowKey = keys 2 6 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers267 : b267.rows.map rowKey = keys 2 6 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers268 : b268.rows.map rowKey = keys 2 6 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers269 : b269.rows.map rowKey = keys 2 6 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers277 : b277.rows.map rowKey = keys 2 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers278 : b278.rows.map rowKey = keys 2 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers279 : emptyBlock.rows.map rowKey = keys 2 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers288 : b288.rows.map rowKey = keys 2 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers289 : b289.rows.map rowKey = keys 2 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers299 : b299.rows.map rowKey = keys 2 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers333 : b333.rows.map rowKey = keys 3 3 3 := rfl
set_option maxRecDepth 32768 in
private theorem covers334 : b334.rows.map rowKey = keys 3 3 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers335 : b335.rows.map rowKey = keys 3 3 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers336 : b336.rows.map rowKey = keys 3 3 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers337 : b337.rows.map rowKey = keys 3 3 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers338 : b338.rows.map rowKey = keys 3 3 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers339 : emptyBlock.rows.map rowKey = keys 3 3 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers344 : b344.rows.map rowKey = keys 3 4 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers345 : b345.rows.map rowKey = keys 3 4 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers346 : b346.rows.map rowKey = keys 3 4 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers347 : b347.rows.map rowKey = keys 3 4 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers348 : b348.rows.map rowKey = keys 3 4 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers349 : b349.rows.map rowKey = keys 3 4 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers355 : b355.rows.map rowKey = keys 3 5 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers356 : b356.rows.map rowKey = keys 3 5 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers357 : b357.rows.map rowKey = keys 3 5 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers358 : b358.rows.map rowKey = keys 3 5 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers359 : b359.rows.map rowKey = keys 3 5 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers366 : b366.rows.map rowKey = keys 3 6 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers367 : b367.rows.map rowKey = keys 3 6 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers368 : b368.rows.map rowKey = keys 3 6 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers369 : emptyBlock.rows.map rowKey = keys 3 6 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers377 : b377.rows.map rowKey = keys 3 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers378 : b378.rows.map rowKey = keys 3 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers379 : b379.rows.map rowKey = keys 3 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers388 : b388.rows.map rowKey = keys 3 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers389 : b389.rows.map rowKey = keys 3 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers399 : emptyBlock.rows.map rowKey = keys 3 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers444 : b444.rows.map rowKey = keys 4 4 4 := rfl
set_option maxRecDepth 32768 in
private theorem covers445 : b445.rows.map rowKey = keys 4 4 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers446 : b446.rows.map rowKey = keys 4 4 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers447 : b447.rows.map rowKey = keys 4 4 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers448 : b448.rows.map rowKey = keys 4 4 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers449 : b449.rows.map rowKey = keys 4 4 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers455 : b455.rows.map rowKey = keys 4 5 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers456 : b456.rows.map rowKey = keys 4 5 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers457 : b457.rows.map rowKey = keys 4 5 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers458 : b458.rows.map rowKey = keys 4 5 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers459 : emptyBlock.rows.map rowKey = keys 4 5 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers466 : b466.rows.map rowKey = keys 4 6 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers467 : b467.rows.map rowKey = keys 4 6 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers468 : b468.rows.map rowKey = keys 4 6 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers469 : b469.rows.map rowKey = keys 4 6 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers477 : b477.rows.map rowKey = keys 4 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers478 : b478.rows.map rowKey = keys 4 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers479 : b479.rows.map rowKey = keys 4 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers488 : b488.rows.map rowKey = keys 4 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers489 : emptyBlock.rows.map rowKey = keys 4 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers499 : b499.rows.map rowKey = keys 4 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers555 : b555.rows.map rowKey = keys 5 5 5 := rfl
set_option maxRecDepth 32768 in
private theorem covers556 : b556.rows.map rowKey = keys 5 5 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers557 : b557.rows.map rowKey = keys 5 5 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers558 : b558.rows.map rowKey = keys 5 5 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers559 : b559.rows.map rowKey = keys 5 5 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers566 : b566.rows.map rowKey = keys 5 6 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers567 : b567.rows.map rowKey = keys 5 6 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers568 : b568.rows.map rowKey = keys 5 6 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers569 : b569.rows.map rowKey = keys 5 6 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers577 : b577.rows.map rowKey = keys 5 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers578 : b578.rows.map rowKey = keys 5 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers579 : emptyBlock.rows.map rowKey = keys 5 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers588 : b588.rows.map rowKey = keys 5 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers589 : b589.rows.map rowKey = keys 5 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers599 : b599.rows.map rowKey = keys 5 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers666 : b666.rows.map rowKey = keys 6 6 6 := rfl
set_option maxRecDepth 32768 in
private theorem covers667 : b667.rows.map rowKey = keys 6 6 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers668 : b668.rows.map rowKey = keys 6 6 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers669 : emptyBlock.rows.map rowKey = keys 6 6 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers677 : b677.rows.map rowKey = keys 6 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers678 : b678.rows.map rowKey = keys 6 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers679 : b679.rows.map rowKey = keys 6 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers688 : b688.rows.map rowKey = keys 6 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers689 : b689.rows.map rowKey = keys 6 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers699 : emptyBlock.rows.map rowKey = keys 6 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers777 : b777.rows.map rowKey = keys 7 7 7 := rfl
set_option maxRecDepth 32768 in
private theorem covers778 : b778.rows.map rowKey = keys 7 7 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers779 : b779.rows.map rowKey = keys 7 7 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers788 : b788.rows.map rowKey = keys 7 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers789 : emptyBlock.rows.map rowKey = keys 7 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers799 : b799.rows.map rowKey = keys 7 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers888 : b888.rows.map rowKey = keys 8 8 8 := rfl
set_option maxRecDepth 32768 in
private theorem covers889 : b889.rows.map rowKey = keys 8 8 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers899 : b899.rows.map rowKey = keys 8 9 9 := rfl
set_option maxRecDepth 32768 in
private theorem covers999 : emptyBlock.rows.map rowKey = keys 9 9 9 := rfl
private theorem cv11 (c : Fin 10) : covers 1 1 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (1 : Fin 10) ≤ 0) h)
  · exact fun _ _ _ => ⟨b111, covers111⟩
  · exact fun _ _ _ => ⟨b112, covers112⟩
  · exact fun _ _ _ => ⟨b113, covers113⟩
  · exact fun _ _ _ => ⟨b114, covers114⟩
  · exact fun _ _ _ => ⟨b115, covers115⟩
  · exact fun _ _ _ => ⟨b116, covers116⟩
  · exact fun _ _ _ => ⟨b117, covers117⟩
  · exact fun _ _ _ => ⟨b118, covers118⟩
  · exact fun _ _ _ => ⟨b119, covers119⟩
private theorem cv12 (c : Fin 10) : covers 1 2 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (2 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (2 : Fin 10) ≤ 1) h)
  · exact fun _ _ _ => ⟨b122, covers122⟩
  · exact fun _ _ _ => ⟨b123, covers123⟩
  · exact fun _ _ _ => ⟨b124, covers124⟩
  · exact fun _ _ _ => ⟨b125, covers125⟩
  · exact fun _ _ _ => ⟨b126, covers126⟩
  · exact fun _ _ _ => ⟨b127, covers127⟩
  · exact fun _ _ _ => ⟨b128, covers128⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers129⟩
private theorem cv13 (c : Fin 10) : covers 1 3 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 2) h)
  · exact fun _ _ _ => ⟨b133, covers133⟩
  · exact fun _ _ _ => ⟨b134, covers134⟩
  · exact fun _ _ _ => ⟨b135, covers135⟩
  · exact fun _ _ _ => ⟨b136, covers136⟩
  · exact fun _ _ _ => ⟨b137, covers137⟩
  · exact fun _ _ _ => ⟨b138, covers138⟩
  · exact fun _ _ _ => ⟨b139, covers139⟩
private theorem cv14 (c : Fin 10) : covers 1 4 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 3) h)
  · exact fun _ _ _ => ⟨b144, covers144⟩
  · exact fun _ _ _ => ⟨b145, covers145⟩
  · exact fun _ _ _ => ⟨b146, covers146⟩
  · exact fun _ _ _ => ⟨b147, covers147⟩
  · exact fun _ _ _ => ⟨b148, covers148⟩
  · exact fun _ _ _ => ⟨b149, covers149⟩
private theorem cv15 (c : Fin 10) : covers 1 5 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 4) h)
  · exact fun _ _ _ => ⟨b155, covers155⟩
  · exact fun _ _ _ => ⟨b156, covers156⟩
  · exact fun _ _ _ => ⟨b157, covers157⟩
  · exact fun _ _ _ => ⟨b158, covers158⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers159⟩
private theorem cv16 (c : Fin 10) : covers 1 6 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact fun _ _ _ => ⟨b166, covers166⟩
  · exact fun _ _ _ => ⟨b167, covers167⟩
  · exact fun _ _ _ => ⟨b168, covers168⟩
  · exact fun _ _ _ => ⟨b169, covers169⟩
private theorem cv17 (c : Fin 10) : covers 1 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b177, covers177⟩
  · exact fun _ _ _ => ⟨b178, covers178⟩
  · exact fun _ _ _ => ⟨b179, covers179⟩
private theorem cv18 (c : Fin 10) : covers 1 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b188, covers188⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers189⟩
private theorem cv19 (c : Fin 10) : covers 1 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨b199, covers199⟩
private theorem cv22 (c : Fin 10) : covers 2 2 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (2 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (2 : Fin 10) ≤ 1) h)
  · exact fun _ _ _ => ⟨b222, covers222⟩
  · exact fun _ _ _ => ⟨b223, covers223⟩
  · exact fun _ _ _ => ⟨b224, covers224⟩
  · exact fun _ _ _ => ⟨b225, covers225⟩
  · exact fun _ _ _ => ⟨b226, covers226⟩
  · exact fun _ _ _ => ⟨b227, covers227⟩
  · exact fun _ _ _ => ⟨b228, covers228⟩
  · exact fun _ _ _ => ⟨b229, covers229⟩
private theorem cv23 (c : Fin 10) : covers 2 3 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 2) h)
  · exact fun _ _ _ => ⟨b233, covers233⟩
  · exact fun _ _ _ => ⟨b234, covers234⟩
  · exact fun _ _ _ => ⟨b235, covers235⟩
  · exact fun _ _ _ => ⟨b236, covers236⟩
  · exact fun _ _ _ => ⟨b237, covers237⟩
  · exact fun _ _ _ => ⟨b238, covers238⟩
  · exact fun _ _ _ => ⟨b239, covers239⟩
private theorem cv24 (c : Fin 10) : covers 2 4 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 3) h)
  · exact fun _ _ _ => ⟨b244, covers244⟩
  · exact fun _ _ _ => ⟨b245, covers245⟩
  · exact fun _ _ _ => ⟨b246, covers246⟩
  · exact fun _ _ _ => ⟨b247, covers247⟩
  · exact fun _ _ _ => ⟨b248, covers248⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers249⟩
private theorem cv25 (c : Fin 10) : covers 2 5 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 4) h)
  · exact fun _ _ _ => ⟨b255, covers255⟩
  · exact fun _ _ _ => ⟨b256, covers256⟩
  · exact fun _ _ _ => ⟨b257, covers257⟩
  · exact fun _ _ _ => ⟨b258, covers258⟩
  · exact fun _ _ _ => ⟨b259, covers259⟩
private theorem cv26 (c : Fin 10) : covers 2 6 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact fun _ _ _ => ⟨b266, covers266⟩
  · exact fun _ _ _ => ⟨b267, covers267⟩
  · exact fun _ _ _ => ⟨b268, covers268⟩
  · exact fun _ _ _ => ⟨b269, covers269⟩
private theorem cv27 (c : Fin 10) : covers 2 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b277, covers277⟩
  · exact fun _ _ _ => ⟨b278, covers278⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers279⟩
private theorem cv28 (c : Fin 10) : covers 2 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b288, covers288⟩
  · exact fun _ _ _ => ⟨b289, covers289⟩
private theorem cv29 (c : Fin 10) : covers 2 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨b299, covers299⟩
private theorem cv33 (c : Fin 10) : covers 3 3 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 2) h)
  · exact fun _ _ _ => ⟨b333, covers333⟩
  · exact fun _ _ _ => ⟨b334, covers334⟩
  · exact fun _ _ _ => ⟨b335, covers335⟩
  · exact fun _ _ _ => ⟨b336, covers336⟩
  · exact fun _ _ _ => ⟨b337, covers337⟩
  · exact fun _ _ _ => ⟨b338, covers338⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers339⟩
private theorem cv34 (c : Fin 10) : covers 3 4 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 3) h)
  · exact fun _ _ _ => ⟨b344, covers344⟩
  · exact fun _ _ _ => ⟨b345, covers345⟩
  · exact fun _ _ _ => ⟨b346, covers346⟩
  · exact fun _ _ _ => ⟨b347, covers347⟩
  · exact fun _ _ _ => ⟨b348, covers348⟩
  · exact fun _ _ _ => ⟨b349, covers349⟩
private theorem cv35 (c : Fin 10) : covers 3 5 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 4) h)
  · exact fun _ _ _ => ⟨b355, covers355⟩
  · exact fun _ _ _ => ⟨b356, covers356⟩
  · exact fun _ _ _ => ⟨b357, covers357⟩
  · exact fun _ _ _ => ⟨b358, covers358⟩
  · exact fun _ _ _ => ⟨b359, covers359⟩
private theorem cv36 (c : Fin 10) : covers 3 6 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact fun _ _ _ => ⟨b366, covers366⟩
  · exact fun _ _ _ => ⟨b367, covers367⟩
  · exact fun _ _ _ => ⟨b368, covers368⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers369⟩
private theorem cv37 (c : Fin 10) : covers 3 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b377, covers377⟩
  · exact fun _ _ _ => ⟨b378, covers378⟩
  · exact fun _ _ _ => ⟨b379, covers379⟩
private theorem cv38 (c : Fin 10) : covers 3 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b388, covers388⟩
  · exact fun _ _ _ => ⟨b389, covers389⟩
private theorem cv39 (c : Fin 10) : covers 3 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨emptyBlock, covers399⟩
private theorem cv44 (c : Fin 10) : covers 4 4 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 3) h)
  · exact fun _ _ _ => ⟨b444, covers444⟩
  · exact fun _ _ _ => ⟨b445, covers445⟩
  · exact fun _ _ _ => ⟨b446, covers446⟩
  · exact fun _ _ _ => ⟨b447, covers447⟩
  · exact fun _ _ _ => ⟨b448, covers448⟩
  · exact fun _ _ _ => ⟨b449, covers449⟩
private theorem cv45 (c : Fin 10) : covers 4 5 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 4) h)
  · exact fun _ _ _ => ⟨b455, covers455⟩
  · exact fun _ _ _ => ⟨b456, covers456⟩
  · exact fun _ _ _ => ⟨b457, covers457⟩
  · exact fun _ _ _ => ⟨b458, covers458⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers459⟩
private theorem cv46 (c : Fin 10) : covers 4 6 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact fun _ _ _ => ⟨b466, covers466⟩
  · exact fun _ _ _ => ⟨b467, covers467⟩
  · exact fun _ _ _ => ⟨b468, covers468⟩
  · exact fun _ _ _ => ⟨b469, covers469⟩
private theorem cv47 (c : Fin 10) : covers 4 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b477, covers477⟩
  · exact fun _ _ _ => ⟨b478, covers478⟩
  · exact fun _ _ _ => ⟨b479, covers479⟩
private theorem cv48 (c : Fin 10) : covers 4 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b488, covers488⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers489⟩
private theorem cv49 (c : Fin 10) : covers 4 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨b499, covers499⟩
private theorem cv55 (c : Fin 10) : covers 5 5 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 4) h)
  · exact fun _ _ _ => ⟨b555, covers555⟩
  · exact fun _ _ _ => ⟨b556, covers556⟩
  · exact fun _ _ _ => ⟨b557, covers557⟩
  · exact fun _ _ _ => ⟨b558, covers558⟩
  · exact fun _ _ _ => ⟨b559, covers559⟩
private theorem cv56 (c : Fin 10) : covers 5 6 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact fun _ _ _ => ⟨b566, covers566⟩
  · exact fun _ _ _ => ⟨b567, covers567⟩
  · exact fun _ _ _ => ⟨b568, covers568⟩
  · exact fun _ _ _ => ⟨b569, covers569⟩
private theorem cv57 (c : Fin 10) : covers 5 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b577, covers577⟩
  · exact fun _ _ _ => ⟨b578, covers578⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers579⟩
private theorem cv58 (c : Fin 10) : covers 5 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b588, covers588⟩
  · exact fun _ _ _ => ⟨b589, covers589⟩
private theorem cv59 (c : Fin 10) : covers 5 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨b599, covers599⟩
private theorem cv66 (c : Fin 10) : covers 6 6 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact fun _ _ _ => ⟨b666, covers666⟩
  · exact fun _ _ _ => ⟨b667, covers667⟩
  · exact fun _ _ _ => ⟨b668, covers668⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers669⟩
private theorem cv67 (c : Fin 10) : covers 6 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b677, covers677⟩
  · exact fun _ _ _ => ⟨b678, covers678⟩
  · exact fun _ _ _ => ⟨b679, covers679⟩
private theorem cv68 (c : Fin 10) : covers 6 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b688, covers688⟩
  · exact fun _ _ _ => ⟨b689, covers689⟩
private theorem cv69 (c : Fin 10) : covers 6 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨emptyBlock, covers699⟩
private theorem cv77 (c : Fin 10) : covers 7 7 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact fun _ _ _ => ⟨b777, covers777⟩
  · exact fun _ _ _ => ⟨b778, covers778⟩
  · exact fun _ _ _ => ⟨b779, covers779⟩
private theorem cv78 (c : Fin 10) : covers 7 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b788, covers788⟩
  · exact fun _ _ _ => ⟨emptyBlock, covers789⟩
private theorem cv79 (c : Fin 10) : covers 7 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨b799, covers799⟩
private theorem cv88 (c : Fin 10) : covers 8 8 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact fun _ _ _ => ⟨b888, covers888⟩
  · exact fun _ _ _ => ⟨b889, covers889⟩
private theorem cv89 (c : Fin 10) : covers 8 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨b899, covers899⟩
private theorem cv99 (c : Fin 10) : covers 9 9 c := by
  fin_cases c
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ _ h => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact fun _ _ _ => ⟨emptyBlock, covers999⟩
private theorem cv1 (b c : Fin 10) : covers 1 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (1 : Fin 10) ≤ 0) h)
  · exact cv11 c
  · exact cv12 c
  · exact cv13 c
  · exact cv14 c
  · exact cv15 c
  · exact cv16 c
  · exact cv17 c
  · exact cv18 c
  · exact cv19 c
private theorem cv2 (b c : Fin 10) : covers 2 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (2 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (2 : Fin 10) ≤ 1) h)
  · exact cv22 c
  · exact cv23 c
  · exact cv24 c
  · exact cv25 c
  · exact cv26 c
  · exact cv27 c
  · exact cv28 c
  · exact cv29 c
private theorem cv3 (b c : Fin 10) : covers 3 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (3 : Fin 10) ≤ 2) h)
  · exact cv33 c
  · exact cv34 c
  · exact cv35 c
  · exact cv36 c
  · exact cv37 c
  · exact cv38 c
  · exact cv39 c
private theorem cv4 (b c : Fin 10) : covers 4 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 2) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (4 : Fin 10) ≤ 3) h)
  · exact cv44 c
  · exact cv45 c
  · exact cv46 c
  · exact cv47 c
  · exact cv48 c
  · exact cv49 c
private theorem cv5 (b c : Fin 10) : covers 5 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 2) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 3) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (5 : Fin 10) ≤ 4) h)
  · exact cv55 c
  · exact cv56 c
  · exact cv57 c
  · exact cv58 c
  · exact cv59 c
private theorem cv6 (b c : Fin 10) : covers 6 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 2) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 3) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 4) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (6 : Fin 10) ≤ 5) h)
  · exact cv66 c
  · exact cv67 c
  · exact cv68 c
  · exact cv69 c
private theorem cv7 (b c : Fin 10) : covers 7 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 2) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 3) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 4) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 5) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (7 : Fin 10) ≤ 6) h)
  · exact cv77 c
  · exact cv78 c
  · exact cv79 c
private theorem cv8 (b c : Fin 10) : covers 8 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 2) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 3) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 4) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 5) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 6) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (8 : Fin 10) ≤ 7) h)
  · exact cv88 c
  · exact cv89 c
private theorem cv9 (b c : Fin 10) : covers 9 b c := by
  fin_cases b
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 0) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 1) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 2) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 3) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 4) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 5) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 6) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 7) h)
  · exact fun _ h _ => False.elim ((by decide : ¬ (9 : Fin 10) ≤ 8) h)
  · exact cv99 c
private theorem covers_all (a b c : Fin 10) : covers a b c := by
  fin_cases a
  · intro h
    exact False.elim ((by decide : ¬ 0 < (0 : Fin 10).val) h)
  · exact cv1 b c
  · exact cv2 b c
  · exact cv3 b c
  · exact cv4 b c
  · exact cv5 b c
  · exact cv6 b c
  · exact cv7 b c
  · exact cv8 b c
  · exact cv9 b c

private theorem sum_filter_nonzero (l : List ℕ) :
    (l.filter (fun d => d ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      simpa using ih
    · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, List.sum_cons, ih]

private theorem seven_dvd_ofDigits (l : List ℕ) (h : ∀ d ∈ l, 7 ∣ d) :
    7 ∣ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.ofDigits_cons]
    exact dvd_add (h a (by simp))
      (dvd_mul_of_dvd_right (ih (fun d hd => h d (by simp [hd]))) _)

private theorem digits_allowed {p : ℕ} (hp : p.Prime)
    (hlen : 3 ≤ (nonzeroDigits p).length) :
    allowed (sorted (nonzeroDigits p)) = true := by
  let l := nonzeroDigits p
  have hperm : (sorted l).Perm l := List.perm_insertionSort _ _
  have hlarge : 10 < p := by
    by_contra! h
    have hd := (Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) p).mpr (by omega)
    have hf := List.length_filter_le (fun d : ℕ => d ≠ 0) (Nat.digits 10 p)
    change 3 ≤ (List.filter (fun d : ℕ => d ≠ 0) (Nat.digits 10 p)).length at hlen
    omega
  have no_small_divisor (d : ℕ) (a : 1 < d) (b : d ≤ 10) : ¬ d ∣ p := by
    rw [hp.dvd_iff_eq (by omega)]
    omega
  have hsum : l.sum % 3 ≠ 0 := by
    intro hz
    apply no_small_divisor 3 (by decide) (by decide)
    apply (Nat.three_dvd_iff p).mpr
    rw [← sum_filter_nonzero (Nat.digits 10 p)]
    exact Nat.dvd_of_mod_eq_zero hz
  have h2 : p % 10 % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)]
    exact fun h => no_small_divisor 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have h5 : p % 10 % 5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
    exact fun h => no_small_divisor 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have hs : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  have hm : p % 10 ∈ l := by
    unfold l nonzeroDigits
    rw [Nat.digits_eq_cons_digits_div (by decide) hp.ne_zero]
    have hpos : p % 10 ≠ 0 := by omega
    simp [hpos]
  have hnot : (sorted l).all (· == 7) = false := by
    cases he : (sorted l).all (· == 7) with
    | false => rfl
    | true =>
      exfalso
      apply no_small_divisor 7 (by decide) (by decide)
      rw [← Nat.ofDigits_digits 10 p]
      apply seven_dvd_ofDigits
      intro d hd
      by_cases hz : d = 0
      · simp [hz]
      · have hd' : d ∈ l := List.mem_filter.mpr ⟨hd, by simpa using hz⟩
        have hg := List.all_eq_true.mp he d (hperm.mem_iff.mpr hd')
        simp [beq_iff_eq.mp hg]
  change allowed (sorted l) = true
  have hu : unitDigit (p % 10) = true := by
    rcases hs with h|h|h|h <;> simp [unitDigit, h]
  simp only [allowed, hnot, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  rw [hperm.sum_eq]
  exact ⟨hsum, ⟨p % 10, hperm.mem_iff.mpr hm, hu⟩⟩





private theorem mem_orderedSuffix {l : List ℕ} {m : ℕ} 
    (hs : l.Pairwise (· ≤ ·)) (hl : ∀ d ∈ l, d < 10) (hm : ∀ d ∈ l, m ≤ d) :
    l ∈ orderedSuffix l.length m := by
  induction l generalizing m with
  | nil => simp [orderedSuffix]
  | cons a t ih =>
    have hh := List.pairwise_cons.mp hs
    simp only [List.length_cons, orderedSuffix, List.mem_flatMap]
    refine ⟨a,List.mem_range.mpr (hl a (by simp)), ?_⟩
    rw [if_pos (hm a (by simp))]
    exact List.mem_map.mpr ⟨t, ih hh.2 (fun d h => hl d (by simp [h])) hh.1, rfl⟩

theorem companion {p : ℕ} (hp : p.Prime) (hlo : 6 ≤ (nonzeroDigits p).length)
    (hhi : (nonzeroDigits p).length ≤ 7) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ sameNonzeroDigits p q := by
  let l := sorted (nonzeroDigits p)
  have hperm : l.Perm (nonzeroDigits p) := List.perm_insertionSort _ _
  have hsort : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hok : allowed l = true := digits_allowed hp (by omega)
  have hlen : 6 ≤ l.length ∧ l.length ≤ 7 := by simpa [hperm.length_eq] using And.intro hlo hhi
  have hmem (d : ℕ) (hd : d ∈ l) : 0 < d ∧ d < 10 := by
    obtain ⟨hd', hnz⟩ := List.mem_filter.mp (hperm.mem_iff.mp hd)
    refine ⟨?_, Nat.digits_lt_base (by decide) hd'⟩
    simpa [Nat.pos_iff_ne_zero] using hnz
  have hshape : ∃ a b c t, l = a::b::c::t := by
    cases h : l with
    | nil => simp [h] at hlen
    | cons a t =>
      cases t with
      | nil => simp [h] at hlen
      | cons b u =>
        cases u with
        | nil => simp [h] at hlen
        | cons c u => exact ⟨a,b,c,u,rfl⟩
  obtain ⟨a,b,c,t,hl⟩ := hshape
  have ba := hmem a (by simp [hl])
  have bb := hmem b (by simp [hl])
  have bc := hmem c (by simp [hl])
  have hsorted : (a::b::c::t).Pairwise (· ≤ ·) := hl ▸ hsort
  have hs₀ := List.pairwise_cons.mp hsorted
  have hs₁ := List.pairwise_cons.mp hs₀.2
  have hs₂ := List.pairwise_cons.mp hs₁.2
  have hab : a ≤ b := hs₀.1 b (by simp)
  have hbc : b ≤ c := hs₁.1 c (by simp)
  have ht : t ∈ orderedSuffix t.length c :=
    mem_orderedSuffix hs₂.2 (fun d hd => (hmem d (by simp [hl,hd])).2) hs₂.1
  have htail : t.length = 3 ∨ t.length = 4 := by
    rw [hl] at hlen
    simp only [List.length_cons] at hlen
    omega
  have ht' : t ∈ orderedSuffix 3 c ++ orderedSuffix 4 c := by
    rcases htail with e|e
    · exact List.mem_append_left _ (e ▸ ht)
    · exact List.mem_append_right _ (e ▸ ht)
  have hk : Nat.ofDigits 10 l ∈ keys a b c := by
    apply List.mem_map.mpr
    refine ⟨l, List.mem_filter.mpr ⟨?_, hok⟩, rfl⟩
    exact List.mem_map.mpr ⟨t, ht', hl.symm⟩
  let A : Fin 10 := ⟨a,ba.2⟩
  let B : Fin 10 := ⟨b,bb.2⟩
  let C : Fin 10 := ⟨c,bc.2⟩
  obtain ⟨block,heq⟩ := covers_all A B C ba.1 hab hbc
  change block.rows.map rowKey = keys a b c at heq
  rw [← heq] at hk
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hk
  have hgood := List.all_eq_true.mp block.ok r hr
  simp only [validRow, decide_eq_true_eq] at hgood
  obtain ⟨hp₁,hp₂,hne,h₁,h₂⟩ := hgood
  have hdigits : Nat.digits 10 (rowKey r) = l := by
    rw [he]
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hd => (hmem d hd).2
    · intro h
      exact (Nat.ne_of_gt (hmem _ (List.getLast_mem h)).1)
  have transfer (q : ℕ) (eq : sorted (nonzeroDigits q) = Nat.digits 10 (rowKey r)) :
      sameNonzeroDigits p q := by
    have hq : (sorted (nonzeroDigits q)).Perm (nonzeroDigits q) := List.perm_insertionSort _ _
    rw [eq, hdigits] at hq
    exact hperm.symm.trans hq
  by_cases e : firstPrime r = p
  · exact ⟨secondPrime r, certifiedPrime_sound hp₂, fun x => hne (e.trans x.symm), transfer _ h₂⟩
  · exact ⟨firstPrime r, certifiedPrime_sound hp₁, e, transfer _ h₁⟩



end A052999Seven

open OMA.S_oeis_a052999

theorem OMA.solution : OMA.R_oeis_a052999_R1_H3_R1_H2_R1.H1 := by
  intro n _hn hlo hhi
  exact A052999Seven.companion (Nat.prime_nth_prime _) hlo hhi
