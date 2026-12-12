import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-
# Auxiliary-prime obstructions for the square-index Thue equation

We use the necessary local condition proved by @Eloitor in PR #264813.
At p = m t^e + 1, scaling both power residues by t^{-1} leaves a pair
of fixed polynomials with multiplier (-m)^(m/e). Integer Bezout
identities show that p must divide a fixed integer. The prime factors
that could occur are eliminated by separate finite-field certificates.
This excludes all odd 15 < t ≤ 65, and for every larger t rules out
prime values of mt+1 (m = 6,8,10,12) and mt²+1 (m = 4,6,8,10,12).
The parent handles m=2. For 4t+1 the common root is zero, and a
second-order lift rules out the gap v-u=1 when 4t+1 is prime.

The open cases are prime t, where the lifting condition just says
that t is not a base-two Wieferich prime, and composite t, where we
retain all the restrictions from the parent and expose a prime factor.
-/
namespace ThueAux

/-- Scale both variables by the inverse of t. When p = m*t^e+1 and e*k = m,
the new right-hand multiplier is (-m)^k. It no longer depends on t. -/
theorem rescale {p m e k t : ℕ} [Fact p.Prime] (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t))
    (hp : p = m*t^e + 1) (he : e = 1 ∨ e = 2) (hk : e*k = m)
    (ho : Odd (m+1)) :
    ∃ x : ZMod p, x^(m+1) = (-(m : ZMod p))^k * x ∧
      (4*(x+1))^(m+1) = (-(m : ZMod p))^k * (4*(x+1)) := by
  have hd : p - 1 ∣ m * (t * t) := by
    rw [hp, Nat.add_sub_cancel]
    apply mul_dvd_mul_left
    rcases he with rfl | rfl
    · rw [pow_one]
      exact dvd_mul_right _ _
    · rw [pow_two]
  obtain ⟨a,ha,hb⟩ := hs m ho p hd
  have hi : (-(m : ZMod p)) * (t : ZMod p)^e = 1 := by
    have h0 : ((m*t^e+1 : ℕ) : ZMod p) = 0 := by rw [← hp, ZMod.natCast_self]
    push_cast at h0
    linear_combination -h0
  have ht : (t : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (show e ≠ 0 by omega), mul_zero] at hi
    exact zero_ne_one hi
  have hC : (-(m : ZMod p))^k * (t : ZMod p)^m = 1 := by
    have heq : (t : ZMod p)^m = ((t : ZMod p)^e)^k := by rw [← pow_mul, hk]
    rw [heq, ← mul_pow, hi, one_pow]
  let x := a / (t : ZMod p)
  have hx : x * t = a := div_mul_cancel₀ _ ht
  have scale (y : ZMod p) (hy : (y*t)^(m+1) = y*t) :
      y^(m+1) = (-(m : ZMod p))^k * y := by
    apply mul_right_cancel₀ (pow_ne_zero (m+1) ht)
    rw [← mul_pow, hy, pow_succ]
    linear_combination -(y * (t : ZMod p)) * hC
  refine ⟨x, scale x (by rwa [hx]), scale (4*(x+1)) ?_⟩
  rw [show 4*(x+1)*(t : ZMod p) = 4*(a+t) by rw [← hx]; ring]
  exact hb

/-- A prime dividing any one of these small factors is too small. -/
theorem factor_bound {p q : ℕ} (hq : 0 < q) (hlt : q < p) (h : p ∣ q) : False :=
  (Nat.not_le.mpr hlt) (Nat.le_of_dvd hq h)

theorem prime_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp h

theorem between {m t r q : ℕ} (h1 : m*r^2 + 1 < q) (h2 : q < m*(r+1)^2 + 1)
    (he : m*t^2 + 1 = q) : False := by
  rcases le_or_gt t r with hl|hl
  · have := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hl 2)
    omega
  · have := Nat.mul_le_mul_left m (Nat.pow_le_pow_left (show r+1 ≤ t by omega) 2)
    omega

set_option maxHeartbeats 2500000 in
private theorem cert1_6 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (heq : p = 6*t^1+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 6) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 6264610556605995276867886796490556160 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (-12922422698405708676870911901696*x^6 - 90459894815367389398953901916160*x^5 - 271371166910731558704248743182336*x^4 - 452285453201656887031205937610752*x^3 - 452285518090323676987321403752448*x^2 - 271371480498689868819167803047936*x + 56737502774058561564036506959104) * hx + (788722088525739054984796869*x^6 + 179194734340128226166907*x^5 - 1236648039570564944033019*x^4 + 4933654220175196229088699*x^3 - 14793618557908684166968507*x^2 + 36996311955590862472406395*x - 36798699228183712857541628268859) * hy
  have hl : 391 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 1 ≠ 0)
    omega
  have hdiv : p ∣ (70*143*323*31*37*43*67*79*103*109*139*151*157*163*199*211*229 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 6264610556605995276867886796490556160 ∣ (70*143*323*31*37*43*67*79*103*109*139*151*157*163*199*211*229 : ℕ)^8))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rw [pow_one] at heq
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 70) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 143) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 323) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 31) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 37) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 43) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 67) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 79) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 103) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 109) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 139) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 151) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 157) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 163) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 199) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 211) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 229) (by decide) (by omega) h

set_option maxHeartbeats 2500000 in
private theorem cert1_8 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (ho : Odd t) (heq : p = 8*t^1+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 8) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 4279150954693877873307125369818040538017728005014814720 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (-1000224592576526190922968123989443540768260096*x^8 - 9002036547691146537886296169817409405269573632*x^7 - 36008085413893121924315064312027446729993355264*x^6 - 84018866046196918779553464315432791516291006464*x^5 - 126028299112087791935757509267590033257280831488*x^4 - 126028299285791145277226488359509200895283822592*x^3 - 84018865994794882419088200006329245550468136960*x^2 - 36008085917722078791392484372764516069272453120*x + 247055475113352322470083741709936169078510583808) * hx + (3815554018312554134075043197591566241334*x^8 + 58038720744398420650687837286141797*x^7 - 522038969109821807997271744837123341*x^6 + 2609985861183789487734568447151018977*x^5 - 9570015536135598813713741943308749497*x^4 + 28711412908836209052338204763900770707*x^3 - 74656104921253109805870037969537451211*x^2 + 174221055137249235253211940303715495567*x - 64014374298303310518558358133623318212437768151) * hy
  have hl : 521 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 1 ≠ 0)
    omega
  have hdiv : p ∣ (210*143*17*37*41*53*73*101*113*137*241*257*401*457*521*1297*2417*4177*4561*6577 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 4279150954693877873307125369818040538017728005014814720 ∣ (210*143*17*37*41*53*73*101*113*137*241*257*401*457*521*1297*2417*4177*4561*6577 : ℕ)^18))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rw [pow_one] at heq
  have hott := Nat.odd_iff.mp ho
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 210) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 143) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 17) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 37) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 41) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 53) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 73) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 101) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 113) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 137) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 241) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 257) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 401) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 457) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 521) (by decide) (by omega) h
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1297) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 2417) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 4177) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 4561) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 6577) h
    omega

set_option maxHeartbeats 2500000 in
private theorem cert1_10 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (ho : Odd t) (heq : p = 10*t^1+1) (h69 : t ≠ 69) (h103 : t ≠ 103) (h151 : t ≠ 151) (h909 : t ≠ 909) (h1083 : t ≠ 1083) (h5841 : t ≠ 5841) (h11919 : t ≠ 11919) (h18717 : t ≠ 18717) (h23791 : t ≠ 23791) (h30297 : t ≠ 30297) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 10) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 3467761532596937445097985214134793056953090107148943636314631005356568637866959664403571235885607835349130358555052879872 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (-36365928411698340875057615746828943310794142721475690249992713291182526440621746576654454801098949873631232*x^10 - 400025247206970935902815466208317353834235133364525803524297506771931934545343253733832922288978973673127936*x^9 - 2000126062648903301340174683219398823881922325017625137001396137137453637473719907001703359666164822662184960*x^8 - 6000378187956074161850981312946956663649178437500904054438273981603462670075710821643743438567164982308372480*x^7 - 12000756375912324692540817128616054909487621982919564505380796175274835823892346659163962624318947820159631360*x^6 - 16801058926324394509592782309107155665692931250860317715204651007031864374148070363623703059059893670703529984*x^5 - 16801058926246071929609380869831104159344713931476164765221692544067390747310834293285550383902544702847582208*x^4 - 12000756376110079111076228341748684785515828571682682501076114760077618363188989945346182778327935777253621760*x^3 - 6000378187597101609840823827947414414203127451891104244637675132903770983021137369248337904622906494660116480*x^2 - 2000126063463457422667217507278569469506789817041791674040393874318205196508223458231896207225977222788546560*x + 346412493974126483572351886585473988747078514481975006011510851450258717954107005250497442222182554888423067648) * hx + (8670312979626260012401966034610019519518409424179956972597292254253036127238690036929715824389207333*x^10 + 8267948433465285704849529022554278269631455710118860640661459957050920496318491439694616919771*x^9 - 90946122764548538400121064617581904106706324373547162380250871395455365326407257263336199091931*x^8 + 545676349193198299995348319331913096152788086692936095218362993663749605910810185737656990178011*x^7 - 2364602213299665689037876877059205240882989009599460233093163999983449163618433451647925597747931*x^6 + 8276140967030868259128303523601937208000198082464608279921724368523966495980428087166793113559771*x^5 - 24828588307000345361176698256198483437375546820316164377028814581209432976880076075089380119884507*x^4 + 66210264207580503567527392421018276902440445536009424342874250969943388465026499370943246907857627*x^3 - 160798945585751895523479173392049625455318402213281925764070496972412245655271249751226282842618587*x^2 + 361806375314020570614117901712635264267106948898006176857997765285176542701103323492832791826308827*x - 86703129797026440807169212179752886080054680620402212794934141220120618866478845302258446992471553668914252507) * hy
  have hl : 651 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 1 ≠ 0)
    omega
  have hdiv : p ∣ (462*221*23*31*41*61*71*101*131*151*181*241*251*271*281*331*641*691*941*1031*1511*1721*2281*3041*3361*7481*9091*10831*12281*14281*58411*119191*187171*237911*244861*302971 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 3467761532596937445097985214134793056953090107148943636314631005356568637866959664403571235885607835349130358555052879872 ∣ (462*221*23*31*41*61*71*101*131*151*181*241*251*271*281*331*641*691*941*1031*1511*1721*2281*3041*3361*7481*9091*10831*12281*14281*58411*119191*187171*237911*244861*302971 : ℕ)^12))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rw [pow_one] at heq
  have hott := Nat.odd_iff.mp ho
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 462) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 221) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 23) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 31) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 41) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 61) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 71) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 101) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 131) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 151) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 181) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 241) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 251) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 271) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 281) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 331) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 641) (by decide) (by omega) h
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 691) h
    exact h69 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 941) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1031) h
    exact h103 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1511) h
    exact h151 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1721) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 2281) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 3041) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 3361) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 7481) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 9091) h
    exact h909 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 10831) h
    exact h1083 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 12281) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 14281) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 58411) h
    exact h5841 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 119191) h
    exact h11919 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 187171) h
    exact h18717 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 237911) h
    exact h23791 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 244861) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 302971) h
    exact h30297 (by omega)

set_option maxHeartbeats 2500000 in
private theorem cert1_12 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (ho : Odd t) (heq : p = 12*t^1+1) (h89 : t ≠ 89) (h129 : t ≠ 129) (h133 : t ≠ 133) (h135 : t ≠ 135) (h281 : t ≠ 281) (h323 : t ≠ 323) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 12) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 3080882713940003518332812657388048929839856903464924937278340556602112863025011251310041637912826167671078631603580237632479229378560 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (-650198515315470943638025160019293945329322431532589260448305627030727214440390936632159071623935985076969431629824*x^12 - 8452580737855914946260091283634273826155068659758904680830754134921792757465880059036317142311386948977852346793984*x^11 - 50715484194606836084541255616062570364491918081000803967646950716801979083931178445676611531239085543584004963303424*x^10 - 185956775380225535008576207096457381739143853132685547875816078678050423437905990593228900148892926940027886046806016*x^9 - 464891938450562952607123801479741721519777569538064057918972456286869810916973139159087171979374292598940189639835648*x^8 - 836805489211018621297393147996913324375514325791346550281118082452730117935726651124299255318235857022936773610700800*x^7 - 1115740652281344620603687537413988537780071805312982275498553282787796760567140679451568916262341377714064730978516992*x^6 - 1115740652281383968024340042500523706441648879313020338312719732609045953781118791650931972954959495805276859196768256*x^5 - 836805489210943471404402172258161974476498675249728083224512014635720358044243683486927249073539781781272863474450432*x^4 - 464891938450739808524924026666506408756399776379231766526570430977712459759813359715319798491583144357373309322526720*x^3 - 185956775379838181990342541976531290693338983870241479130735517061158786686320461134070906212791819944666265706037248*x^2 - 50715484195421931045401737806915085024903211928636574565625120365231503847998757367011915621268667942432139737300992*x + 345533696597071722124566607675400989244968000255974053868850441128780368483365525051297664751166394631792562443451891712) * hx + (9688712884716256613105910420705287833948767655083377069954657957415688253050907502057538503765105978801391*x^12 + 577491412743415895154825635803846672919917766675394490115677400972557036322627204823497223004359748*x^11 - 7507386838581854723534393911817008752024163815116242184898035977021600113634303745642762931453047056*x^10 + 52551711300967734204077484310508049425041784476459403117575153018620876669944903740349861294335116352*x^9 - 262758599250588541813656537954829892376315058457446708403412964515440634223629708141231455536188428544*x^8 + 1051034696514609660435384669854358607298926666739765316840598485489287933481088795516187710373579473920*x^7 - 3573519656267946843088780824600026624166641679464678685182683412506769292476064485380633548181898072064*x^6 + 10720567139697146100405559350300257570347079060985738529762407642384373939819124211213708639651705929728*x^5 - 29098717267588409283302238165001620248038394891158196838437381184118443772530982088395207645383802028032*x^4 + 72746928930467086139330956258556630377413068339136120290824382757659041273272216285666940415393082376192*x^3 - 169743316897004383640022979801398481864624657613870819198189340548951727848915509684564970450899627409408*x^2 + 373436890191821627074894790960028499209368470669275045846643217410188430528627948021735004645460468039680*x - 86385537294443079266996421300893417289682642904691504055693319321733906929750643493071856765719630228797666998894985216) * hy
  have hl : 781 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 1 ≠ 0)
    omega
  have hdiv : p ∣ (770*247*29*31*37*41*43*61*73*89*97*103*109*113*139*157*163*181*199*211*241*277*313*397*733*1069*1549*1597*1621*3373*3877*6481*13633*13681*17737*18913*20593*22369*22993*27529*36073 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 3080882713940003518332812657388048929839856903464924937278340556602112863025011251310041637912826167671078631603580237632479229378560 ∣ (770*247*29*31*37*41*43*61*73*89*97*103*109*113*139*157*163*181*199*211*241*277*313*397*733*1069*1549*1597*1621*3373*3877*6481*13633*13681*17737*18913*20593*22369*22993*27529*36073 : ℕ)^58))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rw [pow_one] at heq
  have hott := Nat.odd_iff.mp ho
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 770) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 247) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 29) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 31) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 37) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 41) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 43) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 61) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 73) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 89) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 97) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 103) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 109) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 113) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 139) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 157) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 163) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 181) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 199) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 211) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 241) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 277) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 313) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 397) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 733) (by decide) (by omega) h
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1069) h
    exact h89 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1549) h
    exact h129 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1597) h
    exact h133 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 1621) h
    exact h135 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 3373) h
    exact h281 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 3877) h
    exact h323 (by omega)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 6481) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 13633) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 13681) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 17737) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 18913) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 20593) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 22369) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 22993) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 27529) h
    omega
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 36073) h
    omega

set_option maxHeartbeats 2500000 in
private theorem cert2_4 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (heq : p = 4*t^2+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 2) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 7967668800 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (660202496*x^4 + 3040464896*x^3 + 5841442816*x^2 + 5616603136*x + 2686600640) * hx + (-644729*x^4 + 254441*x^3 - 529449*x^2 + 1065161*x + 8299655) * hy
  have hl : 16901 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    omega
  have hdiv : p ∣ (2730*493*37 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 7967668800 ∣ (2730*493*37 : ℕ)^6))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rcases hdiv with h | h | h
  · exact factor_bound (p := p) (q := 2730) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 493) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 37) (by decide) (by omega) h

set_option maxHeartbeats 2500000 in
private theorem cert2_6 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (heq : p = 6*t^2+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 3) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 59928446731209197172505685004640 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (-265969047271109057785602392064*x^6 - 1858056435430263756204407095296*x^5 - 5559788223147597193307990900736*x^4 - 9253387067321955823813153062912*x^3 - 9243468077614076334283242717184*x^2 - 5541442555070355372738776236032*x - 1859828667076470695363397550176) * hx + (16233462357855777452734521*x^6 - 227471647186257830493753*x^5 + 32134932055939811646009*x^4 + 1162703037292467675171783*x^3 - 4846911298592920286790599*x^2 + 13668503020716794899311047*x + 3474515696382722470576628305) * hy
  have hl : 25351 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    omega
  have hdiv : p ∣ (23870*12533*223*463*577*727*2137*3889*4969 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 59928446731209197172505685004640 ∣ (23870*12533*223*463*577*727*2137*3889*4969 : ℕ)^5))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 23870) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 12533) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 223) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 463) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 577) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 727) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 2137) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 3889) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 4969) (by decide) (by omega) h

set_option maxHeartbeats 2500000 in
private theorem cert2_8 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (heq : p = 8*t^2+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 4) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 241727738699856466595812127293440 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (62973007679545815657244524544*x^8 + 566696707865765001730510028800*x^7 + 2266701271811648352465313595392*x^6 + 5288701878119587419866112458752*x^5 + 7932723750162190714927299690496*x^4 + 7932448983059550311814440943616*x^3 + 5288144396409720731273578676224*x^2 + 2266290068391671634726165151744*x + 562625184193946523434259038208) * hx + (-240222960203345549229601*x^8 + 230259895886761416209*x^7 - 824915311145940653713*x^6 + 3066945460824042869969*x^5 - 10094002281315848820817*x^4 + 28917663431164854447089*x^3 - 73513037272977755098993*x^2 + 169456053765103244287409*x + 983592686766994086083219919) * hy
  have hl : 33801 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    omega
  have hdiv : p ∣ (30030*11339*1517*6497*26329*257*353*409 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 241727738699856466595812127293440 ∣ (30030*11339*1517*6497*26329*257*353*409 : ℕ)^14))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 30030) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 11339) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 1517) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 6497) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 26329) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 257) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 353) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 409) (by decide) (by omega) h

set_option maxHeartbeats 2500000 in
private theorem cert2_10 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (heq : p = 10*t^2+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 5) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 5851531721809872308172311338779415435566331751289246904905508613786508845956360738626176 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (-53421259757536243635313872191842249355825063450727059214715608726098162986889773056*x^10 - 587633362978630996946621908804868556495543844773781720305034456253413075727142617088*x^9 - 2938159473862719194359787425422680523266814372882691753221828643899744726110363975680*x^8 - 8814467385466945292375385601985804466690774546784028285666985004251390752587608227840*x^7 - 17628916097264645943835963395180690795289798604954903571422971877211111572704728186880*x^6 - 24680460132006840226387237135916651086524815128557153482071592192617731866184512438272*x^5 - 24680440715889057132613492280891371854874932120907903190627109984705484066415878078464*x^4 - 17628874096732883013334952063998821732114058831402722166182931225083090576305375150080*x^3 - 8814431688735102720540306511149434219973594791669883367431491718011543198907068579840*x^2 - 2938142326361201135522603488366225698749468989884998807862870145845942883385323028480*x - 592722800108217444883506811923169183996497877034573009245459535992007571323153894016) * hx + (12736620845207272442654102371178209628063455450708164981535818273090878245089*x^10 - 117863242073784310981108044668774254763885549528850755033429543189317857*x^9 - 1043058593199759087087337800297903946335764150920382099199048357093275423*x^8 + 8306243732994364500631473245650218902123745935822713489517787787234572063*x^7 - 38304931395218928334236842288817225366566308864972968745905357101748123423*x^6 + 136916137867655942167847317854815033903835623594005714759200514318447802143*x^5 - 414397755298120688844938481000329476050670885803701526493158534732884473631*x^4 + 1109821246772740684048006280691699432429669351254244200512890958482433570591*x^3 - 2701549868735989224400757621171388014385274114487693216489974316091131754271*x^2 + 6086806744901351130539013655650464708435669983954124237867675559765946300191*x + 1273649223431856557200461993542311400283118346389191247445860921216033777032682369) * hy
  have hl : 42251 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    omega
  have hdiv : p ∣ (38038*2173*31571*251*281*401*601*641*811*3571*4931*6961*9091*59771*316571*508771*2230411*2428441*3607411*18916721 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 5851531721809872308172311338779415435566331751289246904905508613786508845956360738626176 ∣ (38038*2173*31571*251*281*401*601*641*811*3571*4931*6961*9091*59771*316571*508771*2230411*2428441*3607411*18916721 : ℕ)^7))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 38038) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 2173) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 31571) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 251) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 281) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 401) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 601) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 641) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 811) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 3571) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 4931) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 6961) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 9091) (by decide) (by omega) h
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 59771) h
    exact between (t := t) (m := 10) (r := 77) (q := 59771) (by decide) (by decide) (heq.symm.trans hpeq)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 316571) h
    exact between (t := t) (m := 10) (r := 177) (q := 316571) (by decide) (by decide) (heq.symm.trans hpeq)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 508771) h
    exact between (t := t) (m := 10) (r := 225) (q := 508771) (by decide) (by decide) (heq.symm.trans hpeq)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 2230411) h
    exact between (t := t) (m := 10) (r := 472) (q := 2230411) (by decide) (by decide) (heq.symm.trans hpeq)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 2428441) h
    exact between (t := t) (m := 10) (r := 492) (q := 2428441) (by decide) (by decide) (heq.symm.trans hpeq)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 3607411) h
    exact between (t := t) (m := 10) (r := 600) (q := 3607411) (by decide) (by decide) (heq.symm.trans hpeq)
  · have hpeq := prime_factor hp (by norm_num : Nat.Prime 18916721) h
    exact between (t := t) (m := 10) (r := 1375) (q := 18916721) (by decide) (by decide) (heq.symm.trans hpeq)

set_option maxHeartbeats 2500000 in
private theorem cert2_12 {p t : ℕ} (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
    ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) (ht : 65 < t)
    (heq : p = 12*t^2+1) (hp : p.Prime) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hy⟩ := rescale (k := 6) hs heq (by decide) (by decide) (by decide)
  have hd : p ∣ 2116336472927688975387620095601226513745324882261302529803460382802150327700634899496960 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination (862212125352545078407149632676095853419336659452130915333402180481842689838415872*x^12 + 11208757177224342142079410088475432144566811605267457980967701235821290525873405952*x^11 + 67252543395978511871639834462003210682046830489044328001871694314820187684815765504*x^10 + 246592655688012017675793897776849115401435827434862652781297455240630532965216026624*x^9 + 616481631787049182960467225118529410781980850984064554810662912874302938133976580096*x^8 + 1109666925509579259758192027590855898582161141800802558147422233654311101952117702656*x^7 + 1479555886906348669409180105273480672479848741204220260382828131427482083786332569600*x^6 + 1479555874663163641876197255135061345671102203491323491105527892368152145232673112064*x^5 + 1109666897782212428289476519995273083146956054663770001832852910017453052111146188800*x^4 + 616481605769777223926078051996593454436680067329572096195677396435047627257494372352*x^3 + 246592640824030170396604689771110264331623287520847678045293519495123520873750855680*x^2 + 67252538032311349740037391767042824396329421043062233894152538550546538243616145408*x + 11055301059216009299469488278037825809888996163024675631666553159173770276370202624) * hx + (-12847961863168255663024628649295804700543532661380334426960381574658195523*x^12 + 6740670559960805403237250655142732932680997906898953424549738532931*x^11 - 52141303809876115916451026729700534278612007015118467460170255536195*x^10 + 333304725772165517733179806345930565787763811669523593045942975475779*x^9 - 1629911272250849786866843043417854161689282488843658686929538988994627*x^8 + 6473309333002949915043154544207923049092854813797274597938125249716291*x^7 - 21948205458614474723015294903785602403837683197351901956128651442167875*x^6 + 65762691912747024678251428242499223065630868610114800618915960863940675*x^5 - 178388006157835838945874621082926459446357935702595909810419185513521219*x^4 + 445820379022165567821821761237491432037410713721201410352049010663526467*x^3 - 1040046699708282872949203624883798488442055131574117072871648311831154755*x^2 + 2287837359649493796364184932766501079402689533715845266119356594080215107*x + 38363803772710244004807186471832728826281163319225260836077958495697670949568445) * hy
  have hl : 50701 < p := by
    have hlt := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    omega
  have hdiv : p ∣ (10010*13547*1591*2867*4757*5767*10573*28417*229*337*421*457*661*769*853*1549*1801*2437*2521*3517*3529*4057*5653*6229 : ℕ) :=
    hp.dvd_of_dvd_pow (dvd_trans hd (by decide : 2116336472927688975387620095601226513745324882261302529803460382802150327700634899496960 ∣ (10010*13547*1591*2867*4757*5767*10573*28417*229*337*421*457*661*769*853*1549*1801*2437*2521*3517*3529*4057*5653*6229 : ℕ)^14))
  simp only [hp.dvd_mul, or_assoc] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact factor_bound (p := p) (q := 10010) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 13547) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 1591) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 2867) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 4757) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 5767) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 10573) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 28417) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 229) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 337) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 421) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 457) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 661) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 769) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 853) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 1549) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 1801) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 2437) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 2521) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 3517) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 3529) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 4057) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 5653) (by decide) (by omega) h
  · exact factor_bound (p := p) (q := 6229) (by decide) (by omega) h

end ThueAux

/-
Finite obstructions by polynomial Bézout certificates. For each excluded value
we give a prime p and an even m such that p−1 divides m*t². The displayed
linear combination of the two equations and p=0 is identically 1=0.
-/

namespace ThueSmall

private lemma exclude_17 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 17 := by
  rintro rfl
  let : Fact (Nat.Prime 3469) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 12 ⟨6, rfl⟩ 3469 (by decide +kernel)
  change a ^ 13 = a at ha
  change (4 * (a + 17)) ^ 13 = 4 * (a + 17) at hb
  have hp : (3469 : ZMod 3469) = 0 := ZMod.natCast_self 3469
  apply one_ne_zero (α := ZMod 3469)
  linear_combination
    (1508 * a ^ 12 - 540 * a ^ 11 - 984 * a ^ 10 + 227 * a ^ 9 + 94 * a ^ 8 - 1473 * a ^ 7 - 54 *
      a ^ 6 - 370 * a ^ 5 + 447 * a ^ 4 - 1237 * a ^ 3 - 912 * a ^ 2 - 585 * a + 554) * ha +
    (-1125 * a ^ 12 + 1275 * a ^ 11 - 339 * a ^ 10 + 991 * a ^ 9 - 258 * a ^ 8 + 84 * a ^ 7 - 159
      * a ^ 6 + 1707 * a ^ 5 - 1340 * a ^ 4 + 1012 * a ^ 3 + 859 * a ^ 2 + 1733 * a - 1370) * hb -
    (-21763468 * a ^ 25 - 4785061260 * a ^ 24 - 485147640120 * a ^ 23 - 30025667013585 * a ^ 22 -
      1265146245873834 * a ^ 21 - 38305439236573701 * a ^ 20 - 856736939024673934 * a ^ 19 -
      14313763068278869434 * a ^ 18 - 178257133767367705733 * a ^ 17 - 1627724656184754425449 * a
      ^ 16 - 10502461282058643064272 * a ^ 15 - 44344315242196709851821 * a ^ 14 -
      101102478056832106222142 * a ^ 13 - 35627949098282549726700 * a ^ 12 +
      243130964118477748291160 * a ^ 11 + 67862526257593684055201 * a ^ 10 +
      157231949834134768238502 * a ^ 9 - 28318525103164473360355 * a ^ 8 + 67958975461695083221098
      * a ^ 7 + 163331744103268188655498 * a ^ 6 + 195252960870594443650841 * a ^ 5 -
      46967119940671651243255 * a ^ 4 + 394109099210339062179748 * a ^ 3 +
      347666747445473273165421 * a ^ 2 + 131318479713878674398994 * a - 262501707367284724637629) * hp

private lemma exclude_19 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 19 := by
  rintro rfl
  let : Fact (Nat.Prime 191) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 10 ⟨5, rfl⟩ 191 (by decide +kernel)
  change a ^ 11 = a at ha
  change (4 * (a + 19)) ^ 11 = 4 * (a + 19) at hb
  have hp : (191 : ZMod 191) = 0 := ZMod.natCast_self 191
  apply one_ne_zero (α := ZMod 191)
  linear_combination
    (69 * a ^ 10 - 85 * a ^ 9 - 14 * a ^ 8 + 57 * a ^ 7 - 11 * a ^ 6 + 52 * a ^ 5 - 67 * a ^ 4 +
      16 * a ^ 3 + 47 * a ^ 2 + 84 * a - 24) * ha +
    (-9 * a ^ 10 + 7 * a ^ 9 - 64 * a ^ 8 + 95 * a ^ 7 - 14 * a ^ 6 - 21 * a ^ 5 - 32 * a ^ 4 +
      72 * a ^ 3 + 61 * a ^ 2 + 95 * a - 41) * hb -
    (-197637 * a ^ 21 - 41152491 * a ^ 20 - 3893368178 * a ^ 19 - 220912696057 * a ^ 18 -
      8353079478197 * a ^ 17 - 221027213600564 * a ^ 16 - 4177926804610429 * a ^ 15 -
      56475901177170960 * a ^ 14 - 536667795533763439 * a ^ 13 - 3446467849363619668 * a ^ 12 -
      13931105183784486151 * a ^ 11 - 31854380444335144613 * a ^ 10 - 40863338429499562618 * a ^ 9
      - 29942728554386766219 * a ^ 8 + 212628902618846503089 * a ^ 7 - 74515740682911201864 * a ^
      6 - 68701298017612379711 * a ^ 5 + 54127530089670032304 * a ^ 4 + 309025635686711994563 * a
      ^ 3 + 280759447107457500396 * a ^ 2 + 182297709201848808824 * a - 104881769178907106411) * hp

private lemma exclude_21 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 21 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 21)) ^ 3 = 4 * (a + 21) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (-2 * a ^ 2 + 6 * a + 4) * ha +
    (3 * a ^ 2 - 8 * a + 2) * hb -
    (10 * a ^ 5 + 610 * a ^ 4 + 11678 * a ^ 3 + 58346 * a ^ 2 - 240612 * a + 62381) * hp

private lemma exclude_23 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 23 := by
  rintro rfl
  let : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 47 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 23)) ^ 3 = 4 * (a + 23) at hb
  have hp : (47 : ZMod 47) = 0 := ZMod.natCast_self 47
  apply one_ne_zero (α := ZMod 47)
  linear_combination
    (-6 * a ^ 2 - 22 * a + 2) * ha +
    (-19 * a ^ 2 - 12 * a - 8) * hb -
    (-26 * a ^ 5 - 1802 * a ^ 4 - 42196 * a ^ 3 - 341434 * a ^ 2 - 216078 * a - 132527) * hp

private lemma exclude_25 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 25 := by
  rintro rfl
  let : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 251 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 25)) ^ 3 = 4 * (a + 25) at hb
  have hp : (251 : ZMod 251) = 0 := ZMod.natCast_self 251
  apply one_ne_zero (α := ZMod 251)
  linear_combination
    (23 * a ^ 2 + 97 * a - 120) * ha +
    (82 * a ^ 2 - 53 * a - 3) * hb -
    (21 * a ^ 5 + 1555 * a ^ 4 + 38187 * a ^ 3 + 301265 * a ^ 2 - 212568 * a - 11951) * hp

private lemma exclude_27 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 27 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 27)) ^ 3 = 4 * (a + 27) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (8 * a ^ 2 + 4 * a - 7) * ha +
    (7 * a ^ 2 - 3 * a - 1) * hb -
    (24 * a ^ 5 + 1900 * a ^ 4 + 50743 * a ^ 3 + 441692 * a ^ 2 - 206251 * a - 66295) * hp

private lemma exclude_29 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 29 := by
  rintro rfl
  let : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 59 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 29)) ^ 3 = 4 * (a + 29) at hb
  have hp : (59 : ZMod 59) = 0 := ZMod.natCast_self 59
  apply one_ne_zero (α := ZMod 59)
  linear_combination
    (10 * a ^ 2 - 7 * a + 18) * ha +
    (-2 * a ^ 2 + 22 * a - 10) * hb -
    (-2 * a ^ 5 - 165 * a ^ 4 - 3408 * a ^ 3 + 6357 * a ^ 2 + 554618 * a - 264539) * hp

private lemma exclude_31 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 31 := by
  rintro rfl
  let : Fact (Nat.Prime 311) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 10 ⟨5, rfl⟩ 311 (by decide +kernel)
  change a ^ 11 = a at ha
  change (4 * (a + 31)) ^ 11 = 4 * (a + 31) at hb
  have hp : (311 : ZMod 311) = 0 := ZMod.natCast_self 311
  apply one_ne_zero (α := ZMod 311)
  linear_combination
    (-58 * a ^ 10 - 60 * a ^ 9 + 64 * a ^ 8 - 26 * a ^ 7 - 26 * a ^ 6 - 79 * a ^ 5 - 43 * a ^ 4 +
      99 * a ^ 3 - 91 * a ^ 2 - 50 * a + 54) * ha +
    (-39 * a ^ 10 - 50 * a ^ 9 + 143 * a ^ 8 + 153 * a ^ 7 + 150 * a ^ 6 - 81 * a ^ 5 - 25 * a ^
      4 - 33 * a ^ 3 - 130 * a ^ 2 + 128 * a + 10) * hb -
    (-525974 * a ^ 21 - 180031396 * a ^ 20 - 28028362304 * a ^ 19 - 2620413932982 * a ^ 18 -
      163508810905014 * a ^ 17 - 7152799924086185 * a ^ 16 - 223984381105619629 * a ^ 15 -
      5025745919629443019 * a ^ 14 - 79322369022055554045 * a ^ 13 - 841373701374459241054 * a ^
      12 - 5431771967996939551404 * a ^ 11 - 16331068468641527357608 * a ^ 10 +
      3529470212905021236772 * a ^ 9 + 70390568462096954493982 * a ^ 8 + 69026992405561547379850 *
      a ^ 7 + 40983563736490831163373 * a ^ 6 - 31674420890425422469107 * a ^ 5 -
      14884741162465695700949 * a ^ 4 - 24585984773192930448359 * a ^ 3 - 28787269369986362906330
      * a ^ 2 + 45077899955593024152686 * a + 3426716279115703160209) * hp

private lemma exclude_33 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 33 := by
  rintro rfl
  let : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 23 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 33)) ^ 3 = 4 * (a + 33) at hb
  have hp : (23 : ZMod 23) = 0 := ZMod.natCast_self 23
  apply one_ne_zero (α := ZMod 23)
  linear_combination
    (-7 * a ^ 2 + a - 4) * ha +
    (-6 * a ^ 2 + 10 * a - 8) * hb -
    (-17 * a ^ 5 - 1625 * a ^ 4 - 51811 * a ^ 3 - 511255 * a ^ 2 + 927204 * a - 799943) * hp

private lemma exclude_35 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 35 := by
  rintro rfl
  let : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 71 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 35)) ^ 3 = 4 * (a + 35) at hb
  have hp : (71 : ZMod 71) = 0 := ZMod.natCast_self 71
  apply one_ne_zero (α := ZMod 71)
  linear_combination
    (-3 * a ^ 2 - 2 * a + 5) * ha +
    (30 * a ^ 2 - 6 * a - 12) * hb -
    (27 * a ^ 5 + 2834 * a ^ 4 + 98800 * a ^ 3 + 1138366 * a ^ 2 - 271627 * a - 463751) * hp

private lemma exclude_37 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 37 := by
  rintro rfl
  let : Fact (Nat.Prime 5477) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 4 ⟨2, rfl⟩ 5477 (by decide +kernel)
  change a ^ 5 = a at ha
  change (4 * (a + 37)) ^ 5 = 4 * (a + 37) at hb
  have hp : (5477 : ZMod 5477) = 0 := ZMod.natCast_self 5477
  apply one_ne_zero (α := ZMod 5477)
  linear_combination
    (1790 * a ^ 4 - 668 * a ^ 3 + 1976 * a ^ 2 - 1154 * a - 1744) * ha +
    (-2537 * a ^ 4 - 2254 * a ^ 3 - 1028 * a ^ 2 - 2684 * a - 1463) * hb -
    (-474 * a ^ 9 - 88172 * a ^ 8 - 6571688 * a ^ 7 - 246066010 * a ^ 6 - 4661008354 * a ^ 5 -
      36944981528 * a ^ 4 - 31281642832 * a ^ 3 - 18168733030 * a ^ 2 - 37360700372 * a -
      18967502993) * hp

private lemma exclude_39 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 39 := by
  rintro rfl
  let : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 79 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 39)) ^ 3 = 4 * (a + 39) at hb
  have hp : (79 : ZMod 79) = 0 := ZMod.natCast_self 79
  apply one_ne_zero (α := ZMod 79)
  linear_combination
    (15 * a ^ 2 + 7 * a + 23) * ha +
    (a ^ 2 - 27 * a + 13) * hb -
    (a ^ 5 + 73 * a ^ 4 + 1148 * a ^ 3 - 50521 * a ^ 2 - 1249401 * a + 624701) * hp

private lemma exclude_41 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 41 := by
  rintro rfl
  let : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 83 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 41)) ^ 3 = 4 * (a + 41) at hb
  have hp : (83 : ZMod 83) = 0 := ZMod.natCast_self 83
  apply one_ne_zero (α := ZMod 83)
  linear_combination
    (30 * a ^ 2 - 41 * a + 38) * ha +
    (-29 * a ^ 2 - 26 * a - 14) * hb -
    (-22 * a ^ 5 - 2771 * a ^ 4 - 115244 * a ^ 3 - 1643545 * a ^ 2 - 1436130 * a - 743987) * hp

private lemma exclude_43 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 43 := by
  rintro rfl
  let : Fact (Nat.Prime 431) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 10 ⟨5, rfl⟩ 431 (by decide +kernel)
  change a ^ 11 = a at ha
  change (4 * (a + 43)) ^ 11 = 4 * (a + 43) at hb
  have hp : (431 : ZMod 431) = 0 := ZMod.natCast_self 431
  apply one_ne_zero (α := ZMod 431)
  linear_combination
    (-169 * a ^ 10 + 89 * a ^ 9 + 8 * a ^ 8 + 187 * a ^ 7 - 205 * a ^ 6 - 36 * a ^ 5 + 210 * a ^
      4 + 2 * a ^ 3 - 55 * a ^ 2 - 122 * a + 184) * ha +
    (61 * a ^ 10 + 201 * a ^ 9 + 56 * a ^ 8 - 203 * a ^ 7 + 121 * a ^ 6 + 215 * a ^ 5 - 170 * a ^
      4 - 150 * a ^ 3 + 191 * a ^ 2 - 157 * a + 215) * hb -
    (593625 * a ^ 21 + 282740855 * a ^ 20 + 61294488184 * a ^ 19 + 7986742440117 * a ^ 18 +
      695445895679933 * a ^ 17 + 42531556992581860 * a ^ 16 + 1867104451474701006 * a ^ 15 +
      58995649943936166558 * a ^ 14 + 1321754255806290742279 * a ^ 13 + 20224877310806261831770 *
      a ^ 12 + 196067884433059532075683 * a ^ 11 + 1028021617490124951353769 * a ^ 10 +
      1895138381212419500640180 * a ^ 9 + 73237100709126223571327 * a ^ 8 -
      1501379339963986806345277 * a ^ 7 + 1543268982063000951166788 * a ^ 6 +
      1514165071914109626271550 * a ^ 5 - 1835787920964532188095022 * a ^ 4 -
      952852298643306238042643 * a ^ 3 + 1421929702328225562668934 * a ^ 2 -
      922435094573524229827816 * a + 1944348483659879504048869) * hp

private lemma exclude_45 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 45 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 45)) ^ 3 = 4 * (a + 45) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (a ^ 2 - 5 * a + 8) * ha +
    (8 * a ^ 2 + a + 9) * hb -
    (27 * a ^ 5 + 3641 * a ^ 4 + 164189 * a ^ 3 + 2480059 * a ^ 2 + 491104 * a + 2762441) * hp

private lemma exclude_47 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 47 := by
  rintro rfl
  let : Fact (Nat.Prime 8837) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 4 ⟨2, rfl⟩ 8837 (by decide +kernel)
  change a ^ 5 = a at ha
  change (4 * (a + 47)) ^ 5 = 4 * (a + 47) at hb
  have hp : (8837 : ZMod 8837) = 0 := ZMod.natCast_self 8837
  apply one_ne_zero (α := ZMod 8837)
  linear_combination
    (-2241 * a ^ 4 - 4222 * a ^ 3 - 1277 * a ^ 2 - 2371 * a + 1455) * ha +
    (-110 * a ^ 4 + 3986 * a ^ 3 + 3941 * a ^ 2 + 665 * a + 586) * hb -
    (-13 * a ^ 9 - 2534 * a ^ 8 - 172569 * a ^ 7 - 2923303 * a ^ 6 + 178655240 * a ^ 5 +
      8821740134 * a ^ 4 + 117154160829 * a ^ 3 + 106685343703 * a ^ 2 + 19329566633 * a +
      15573348667) * hp

private lemma exclude_49 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 49 := by
  rintro rfl
  let : Fact (Nat.Prime 1373) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 4 ⟨2, rfl⟩ 1373 (by decide +kernel)
  change a ^ 5 = a at ha
  change (4 * (a + 49)) ^ 5 = 4 * (a + 49) at hb
  have hp : (1373 : ZMod 1373) = 0 := ZMod.natCast_self 1373
  apply one_ne_zero (α := ZMod 1373)
  linear_combination
    (361 * a ^ 4 + 15 * a ^ 3 - 237 * a ^ 2 - 84 * a - 135) * ha +
    (-176 * a ^ 4 + 679 * a ^ 3 + 537 * a ^ 2 + 431 * a - 370) * hb -
    (-131 * a ^ 9 - 31653 * a ^ 8 - 3027153 * a ^ 7 - 142172260 * a ^ 6 - 3178046704 * a ^ 5 -
      22003031527 * a ^ 4 + 154962873233 * a ^ 3 + 122072325380 * a ^ 2 + 82846261615 * a -
      77949178637) * hp

private lemma exclude_51 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 51 := by
  rintro rfl
  let : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 103 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 51)) ^ 3 = 4 * (a + 51) at hb
  have hp : (103 : ZMod 103) = 0 := ZMod.natCast_self 103
  apply one_ne_zero (α := ZMod 103)
  linear_combination
    (-8 * a ^ 2 + 33 * a) * ha +
    (13 * a ^ 2 - 47 * a + 17) * hb -
    (8 * a ^ 5 + 1207 * a ^ 4 + 58572 * a ^ 3 + 845225 * a ^ 2 - 3791408 * a + 1401173) * hp

private lemma exclude_53 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 53 := by
  rintro rfl
  let : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 107 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 53)) ^ 3 = 4 * (a + 53) at hb
  have hp : (107 : ZMod 107) = 0 := ZMod.natCast_self 107
  apply one_ne_zero (α := ZMod 107)
  linear_combination
    (-24 * a ^ 2 + 3 * a - 16) * ha +
    (-13 * a ^ 2 + 49 * a - 18) * hb -
    (-8 * a ^ 5 - 1207 * a ^ 4 - 60876 * a ^ 3 - 912329 * a ^ 2 + 4272524 * a - 1602827) * hp

private lemma exclude_55 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 55 := by
  rintro rfl
  let : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 23 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 55)) ^ 3 = 4 * (a + 55) at hb
  have hp : (23 : ZMod 23) = 0 := ZMod.natCast_self 23
  apply one_ne_zero (α := ZMod 23)
  linear_combination
    (10 * a ^ 2 - 5 * a + 9) * ha +
    (2 * a ^ 2 - 9 * a - 1) * hb -
    (6 * a ^ 5 + 893 * a ^ 4 + 46369 * a ^ 3 + 698167 * a ^ 2 - 4191775 * a - 462947) * hp

private lemma exclude_57 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 57 := by
  rintro rfl
  let : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 8 ⟨4, rfl⟩ 73 (by decide +kernel)
  change a ^ 9 = a at ha
  change (4 * (a + 57)) ^ 9 = 4 * (a + 57) at hb
  have hp : (73 : ZMod 73) = 0 := ZMod.natCast_self 73
  apply one_ne_zero (α := ZMod 73)
  linear_combination
    (-18 * a ^ 8 - 26 * a ^ 7 - 9 * a ^ 6 - 9 * a ^ 5 + 22 * a ^ 4 + 11 * a ^ 3 - 6 * a ^ 2 - 2 *
      a + 11) * ha +
    (18 * a ^ 8 - 10 * a ^ 7 - 3 * a ^ 6 + 27 * a ^ 5 - 9 * a ^ 4 + 30 * a ^ 3 + 14 * a ^ 2 - 20
      * a - 22) * hb -
    (64638 * a ^ 17 + 33123510 * a ^ 16 + 7541915199 * a ^ 15 + 1001320644159 * a ^ 14 +
      85412659776358 * a ^ 13 + 4852513501046195 * a ^ 12 + 183481139418125354 * a ^ 11 +
      4444859422915697678 * a ^ 10 + 62272318346773289773 * a ^ 9 + 374053288927367086698 * a ^ 8
      - 232147120071127209195 * a ^ 7 + 26849916104145629697 * a ^ 6 + 591130365747553930226 * a ^
      5 - 93909686460419752583 * a ^ 4 + 729381660273240279142 * a ^ 3 + 241728872670132070666 * a
      ^ 2 - 535392176426215150795 * a - 501780111538470701857) * hp

private lemma exclude_59 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 59 := by
  rintro rfl
  let : Fact (Nat.Prime 20887) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 6 ⟨3, rfl⟩ 20887 (by decide +kernel)
  change a ^ 7 = a at ha
  change (4 * (a + 59)) ^ 7 = 4 * (a + 59) at hb
  have hp : (20887 : ZMod 20887) = 0 := ZMod.natCast_self 20887
  apply one_ne_zero (α := ZMod 20887)
  linear_combination
    (6493 * a ^ 6 - 8610 * a ^ 5 - 1028 * a ^ 4 + 1907 * a ^ 3 + 9495 * a ^ 2 + 9017 * a - 2873) * ha +
    (-9410 * a ^ 6 - 7685 * a ^ 5 + 1194 * a ^ 4 - 3585 * a ^ 3 - 6971 * a ^ 2 - 4957 * a - 8579) * hb -
    (-7381 * a ^ 13 - 3054510 * a ^ 12 - 542069916 * a ^ 11 - 53499102075 * a ^ 10 -
      3173735303039 * a ^ 9 - 113368729965649 * a ^ 8 - 2269560679026850 * a ^ 7 -
      20136590331372126 * a ^ 6 - 14770118777347896 * a ^ 5 + 1416730785432591 * a ^ 4 -
      8674145474237593 * a ^ 3 - 14857387940432327 * a ^ 2 - 11663657975903449 * a -
      16747293129223243) * hp

private lemma exclude_61 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 61 := by
  rintro rfl
  let : Fact (Nat.Prime 367) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 6 ⟨3, rfl⟩ 367 (by decide +kernel)
  change a ^ 7 = a at ha
  change (4 * (a + 61)) ^ 7 = 4 * (a + 61) at hb
  have hp : (367 : ZMod 367) = 0 := ZMod.natCast_self 367
  apply one_ne_zero (α := ZMod 367)
  linear_combination
    (-134 * a ^ 6 - 156 * a ^ 5 + 143 * a ^ 4 + 72 * a ^ 3 - 63 * a ^ 2 - 12 * a - 138) * ha +
    (41 * a ^ 6 + 91 * a ^ 5 + 7 * a ^ 4 + 104 * a ^ 3 + 43 * a ^ 2 - 35 * a + 40) * hb -
    (1830 * a ^ 13 + 785628 * a ^ 12 + 144761569 * a ^ 11 + 14858620984 * a ^ 10 + 919303461327 *
      a ^ 9 + 34435872185676 * a ^ 8 + 732351083862568 * a ^ 7 + 7225291685077924 * a ^ 6 +
      12963416239563383 * a ^ 5 + 2689835810009428 * a ^ 4 + 15256829618293565 * a ^ 3 +
      5501136086768676 * a ^ 2 - 4266549602450406 * a + 5612065245271697) * hp

private lemma exclude_63 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 63 := by
  rintro rfl
  let : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 43 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 63)) ^ 3 = 4 * (a + 63) at hb
  have hp : (43 : ZMod 43) = 0 := ZMod.natCast_self 43
  apply one_ne_zero (α := ZMod 43)
  linear_combination
    (10 * a ^ 2 + 11) * ha +
    (20 * a ^ 2 + 4 * a - 17) * hb -
    (30 * a ^ 5 + 5632 * a ^ 4 + 355539 * a ^ 3 + 7509248 * a ^ 2 + 1187355 * a - 6326671) * hp

private lemma exclude_65 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 65 := by
  rintro rfl
  let : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 131 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 65)) ^ 3 = 4 * (a + 65) at hb
  have hp : (131 : ZMod 131) = 0 := ZMod.natCast_self 131
  apply one_ne_zero (α := ZMod 131)
  linear_combination
    (64 * a ^ 2 + 37 * a - 59) * ha +
    (-a ^ 2 + 45 * a - 22) * hb -
    (-73 * a ^ 4 - 1917 * a ^ 3 + 142393 * a ^ 2 + 5901237 * a - 2951651) * hp

private lemma exclude_69 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 69 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 69)) ^ 3 = 4 * (a + 69) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (-a ^ 2 - 5 * a - 8) * ha +
    (-8 * a ^ 2 + a - 9) * hb -
    (-27 * a ^ 5 - 5575 * a ^ 4 - 384221 * a ^ 3 - 8810501 * a ^ 2 + 673544 * a - 9958879) * hp

private lemma exclude_103 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 103 := by
  rintro rfl
  let : Fact (Nat.Prime 42437) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 4 ⟨2, rfl⟩ 42437 (by decide +kernel)
  change a ^ 5 = a at ha
  change (4 * (a + 103)) ^ 5 = 4 * (a + 103) at hb
  have hp : (42437 : ZMod 42437) = 0 := ZMod.natCast_self 42437
  apply one_ne_zero (α := ZMod 42437)
  linear_combination
    (-14116 * a ^ 4 - 19499 * a ^ 3 + 12558 * a ^ 2 + 9420 * a - 20670) * ha +
    (-8772 * a ^ 4 + 6720 * a ^ 3 - 5975 * a ^ 2 + 11417 * a - 2836) * hb -
    (-212 * a ^ 9 - 108847 * a ^ 8 - 22372426 * a ^ 7 - 2295817636 * a ^ 6 - 117360008450 * a ^ 5
      - 2364098929953 * a ^ 4 + 1801663198966 * a ^ 3 - 1517109885244 * a ^ 2 + 3155184154282 * a
      - 793318591133) * hp

private lemma exclude_151 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 151 := by
  rintro rfl
  let : Fact (Nat.Prime 907) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 6 ⟨3, rfl⟩ 907 (by decide +kernel)
  change a ^ 7 = a at ha
  change (4 * (a + 151)) ^ 7 = 4 * (a + 151) at hb
  have hp : (907 : ZMod 907) = 0 := ZMod.natCast_self 907
  apply one_ne_zero (α := ZMod 907)
  linear_combination
    (-44 * a ^ 6 - 256 * a ^ 5 + 104 * a ^ 4 + 52 * a ^ 3 + 34 * a ^ 2 - 52 * a + 15) * ha +
    (-312 * a ^ 6 + 47 * a ^ 5 + 136 * a ^ 4 + 383 * a ^ 3 - 382 * a ^ 2 + 120 * a - 265) * hb -
    (-5636 * a ^ 13 - 5956352 * a ^ 12 - 2697712072 * a ^ 11 - 678741543140 * a ^ 10 -
      102448259359578 * a ^ 9 - 9275440788469532 * a ^ 8 - 466211327992154447 * a ^ 7 -
      10013395352046756436 * a ^ 6 + 1734799974377893436 * a ^ 5 + 4960082912488982736 * a ^ 4 +
      11814596589657037014 * a ^ 3 - 12179379863654855084 * a ^ 2 + 3482798940030702975 * a -
      8568349190613500143) * hp

private lemma exclude_909 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 909 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 909)) ^ 3 = 4 * (a + 909) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (-5 * a ^ 2 + 9 * a + 3) * ha +
    (-2 * a ^ 2 - 3 * a + 3) * hb -
    (-7 * a ^ 5 - 18381 * a ^ 4 - 16727120 * a ^ 3 - 5084992311 * a ^ 2 - 7564906401 * a +
      7589955761) * hp

private lemma exclude_1083 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 1083 := by
  rintro rfl
  let : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 4 ⟨2, rfl⟩ 229 (by decide +kernel)
  change a ^ 5 = a at ha
  change (4 * (a + 1083)) ^ 5 = 4 * (a + 1083) at hb
  have hp : (229 : ZMod 229) = 0 := ZMod.natCast_self 229
  apply one_ne_zero (α := ZMod 229)
  linear_combination
    (88 * a ^ 4 - 90 * a ^ 3 - 91 * a ^ 2 + 66 * a + 94) * ha +
    (84 * a ^ 4 - 27 * a ^ 3 + 29 * a ^ 2 + a + 85) * hb -
    (376 * a ^ 9 + 2033838 * a ^ 8 + 4404901825 * a ^ 7 + 4769801202970 * a ^ 6 +
      2582081689491070 * a ^ 5 + 558781943386853022 * a ^ 4 - 178982858654394385 * a ^ 3 +
      193234532453613350 * a ^ 2 + 9276403740314554 * a + 566272776070726631) * hp

private lemma exclude_5841 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 5841 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 5841)) ^ 3 = 4 * (a + 5841) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (8 * a ^ 2 + 4 * a - 7) * ha +
    (7 * a ^ 2 - 3 * a - 1) * hb -
    (24 * a ^ 5 + 413164 * a ^ 4 + 2413171639 * a ^ 3 + 4697755596260 * a ^ 2 - 2014111884499 * a
      - 671255706799) * hp

private lemma exclude_11919 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 11919 := by
  rintro rfl
  let : Fact (Nat.Prime 523) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 523 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 11919)) ^ 3 = 4 * (a + 11919) at hb
  have hp : (523 : ZMod 523) = 0 := ZMod.natCast_self 523
  apply one_ne_zero (α := ZMod 523)
  linear_combination
    (-63 * a ^ 2 - 15 * a - 254) * ha +
    (-236 * a ^ 2 - 59 * a - 177) * hb -
    (-29 * a ^ 5 - 1032653 * a ^ 4 - 12308362893 * a ^ 3 - 48903177797311 * a ^ 2 -
      12234256077694 * a - 36675074997487) * hp

private lemma exclude_18717 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 18717 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 18717)) ^ 3 = 4 * (a + 18717) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (-2 * a ^ 2 + 6 * a + 4) * ha +
    (3 * a ^ 2 - 8 * a + 2) * hb -
    (10 * a ^ 5 + 567394 * a ^ 4 + 10618898846 * a ^ 3 + 66232429494218 * a ^ 2 - 176688253630692
      * a + 44173833476333) * hp

private lemma exclude_23791 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 23791 := by
  rintro rfl
  let : Fact (Nat.Prime 149) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 4 ⟨2, rfl⟩ 149 (by decide +kernel)
  change a ^ 5 = a at ha
  change (4 * (a + 23791)) ^ 5 = 4 * (a + 23791) at hb
  have hp : (149 : ZMod 149) = 0 := ZMod.natCast_self 149
  apply one_ne_zero (α := ZMod 149)
  linear_combination
    (-74 * a ^ 4 - 41 * a ^ 3 - 64 * a ^ 2 - 24 * a - 61) * ha +
    (51 * a ^ 4 - 31 * a ^ 3 + 4 * a ^ 2 - 41 * a - 62) * hb -
    (350 * a ^ 9 + 41693115 * a ^ 8 + 1983826605248 * a ^ 7 + 47196615832685128 * a ^ 6 +
      561412999318366022909 * a ^ 5 + 2671110575230421273374765 * a ^ 4 -
      1623779670758957389437148 * a ^ 3 + 209074222050092061980572 * a ^ 2 -
      2148320290685413852126259 * a - 3247647334910795200025429) * hp

private lemma exclude_30297 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 30297 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 30297)) ^ 3 = 4 * (a + 30297) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (-8 * a ^ 2 + 4 * a + 7) * ha +
    (-7 * a ^ 2 - 3 * a + 1) * hb -
    (-24 * a ^ 5 - 2143124 * a ^ 4 - 64930846519 * a ^ 3 - 655755170109460 * a ^ 2 -
      281016728568965 * a + 93675334757657) * hp

private lemma exclude_89 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 89 := by
  rintro rfl
  let : Fact (Nat.Prime 179) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 179 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 89)) ^ 3 = 4 * (a + 89) at hb
  have hp : (179 : ZMod 179) = 0 := ZMod.natCast_self 179
  apply one_ne_zero (α := ZMod 179)
  linear_combination
    (37 * a ^ 2 - 84 * a + 45) * ha +
    (19 * a ^ 2 + 41 * a - 30) * hb -
    (7 * a ^ 5 + 1828 * a ^ 4 + 165332 * a ^ 3 + 5134508 * a ^ 2 + 10079325 * a - 7561619) * hp

private lemma exclude_129 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 129 := by
  rintro rfl
  let : Fact (Nat.Prime 431) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 10 ⟨5, rfl⟩ 431 (by decide +kernel)
  change a ^ 11 = a at ha
  change (4 * (a + 129)) ^ 11 = 4 * (a + 129) at hb
  have hp : (431 : ZMod 431) = 0 := ZMod.natCast_self 431
  apply one_ne_zero (α := ZMod 431)
  linear_combination
    (-118 * a ^ 10 - 118 * a ^ 9 + 144 * a ^ 8 - 41 * a ^ 7 + 102 * a ^ 6 - 39 * a ^ 5 - 188 * a
      ^ 4 - 193 * a ^ 3 + 79 * a ^ 2 + 82 * a - 170) * ha +
    (114 * a ^ 10 - 27 * a ^ 9 + 125 * a ^ 8 + 36 * a ^ 7 - 66 * a ^ 6 - 138 * a ^ 5 + 58 * a ^ 4
      - 165 * a ^ 3 - 194 * a ^ 2 + 129 * a + 124) * hb -
    (1109398 * a ^ 21 + 1573973398 * a ^ 20 + 1015010688112 * a ^ 19 + 392714197907033 * a ^ 18 +
      101289908878949754 * a ^ 17 + 18285984122509697271 * a ^ 16 + 2357708623138779027964 * a ^
      15 + 217096032424160732516209 * a ^ 14 + 13988529120870807225938785 * a ^ 13 +
      600526291382823831519925070 * a ^ 12 + 15445677615964901829851821884 * a ^ 11 +
      179608691083673289695847726854 * a ^ 10 - 25996611750166763014951990120 * a ^ 9 +
      204804699342341274097832429803 * a ^ 8 + 47933005269163832988336457614 * a ^ 7 -
      124299016002861429399669242151 * a ^ 6 - 214053622312984676995721071420 * a ^ 5 +
      69366279101333766551480059043 * a ^ 4 - 290137644143669765376211342909 * a ^ 3 -
      292514122134129168846407316242 * a ^ 2 + 223600547774736420567521266730 * a +
      198651172574545058783564020129) * hp

private lemma exclude_133 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 133 := by
  rintro rfl
  let : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 10 ⟨5, rfl⟩ 71 (by decide +kernel)
  change a ^ 11 = a at ha
  change (4 * (a + 133)) ^ 11 = 4 * (a + 133) at hb
  have hp : (71 : ZMod 71) = 0 := ZMod.natCast_self 71
  apply one_ne_zero (α := ZMod 71)
  linear_combination
    (-14 * a ^ 10 + 27 * a ^ 9 + 15 * a ^ 8 - a ^ 7 - 22 * a ^ 6 - 34 * a ^ 5 - 2 * a ^ 4 + 12 *
      a ^ 3 - 34 * a ^ 2 + 3 * a + 7) * ha +
    (23 * a ^ 10 - 14 * a ^ 9 - 28 * a ^ 8 + 25 * a ^ 7 - 13 * a ^ 6 - 27 * a ^ 5 + 5 * a ^ 4 -
      26 * a ^ 3 - 14 * a ^ 2 + 29) * hb -
    (1358718 * a ^ 21 + 1986977677 * a ^ 20 + 1320678518265 * a ^ 19 + 526627118798473 * a ^ 18 +
      139974834185007046 * a ^ 17 + 26037353167462301234 * a ^ 16 + 3458339755739980016914 * a ^
      15 + 327922552497854935200148 * a ^ 14 + 21744479595238347322916402 * a ^ 13 +
      959339922120534867710508133 * a ^ 12 + 25265737544053105840472719359 * a ^ 11 +
      296049494327693101008616312487 * a ^ 10 - 220967716275200158449041042369 * a ^ 9 -
      353442804582731606683019234485 * a ^ 8 + 324412393985833995327257362938 * a ^ 7 -
      207093473439383158545356803362 * a ^ 6 - 362881441535186124517998156122 * a ^ 5 +
      38183574649558326295518252616 * a ^ 4 - 369515943078288053107575359090 * a ^ 3 -
      189274217339105265852022038077 * a ^ 2 + 32636881049238650175385342931 * a +
      394609561777158224847840964333) * hp

private lemma exclude_135 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 135 := by
  rintro rfl
  let : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 19 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 135)) ^ 3 = 4 * (a + 135) at hb
  have hp : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  apply one_ne_zero (α := ZMod 19)
  linear_combination
    (-2 * a ^ 2 + 6 * a + 4) * ha +
    (3 * a ^ 2 - 8 * a + 2) * hb -
    (10 * a ^ 5 + 4066 * a ^ 4 + 541598 * a ^ 3 + 23392034 * a ^ 2 - 65932068 * a + 16575101) * hp

private lemma exclude_281 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 281 := by
  rintro rfl
  let : Fact (Nat.Prime 563) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 2 ⟨1, rfl⟩ 563 (by decide +kernel)
  change a ^ 3 = a at ha
  change (4 * (a + 281)) ^ 3 = 4 * (a + 281) at hb
  have hp : (563 : ZMod 563) = 0 := ZMod.natCast_self 563
  apply one_ne_zero (α := ZMod 563)
  linear_combination
    (-107 * a ^ 2 - 223 * a - 99) * ha +
    (204 * a ^ 2 - 16 * a - 94) * hb -
    (23 * a ^ 5 + 19547 * a ^ 4 + 5491784 * a ^ 3 + 514101589 * a ^ 2 - 42887431 * a - 237092627) * hp

private lemma exclude_323 {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 323 := by
  rintro rfl
  let : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  obtain ⟨a, ha, hb⟩ := hs 8 ⟨4, rfl⟩ 137 (by decide +kernel)
  change a ^ 9 = a at ha
  change (4 * (a + 323)) ^ 9 = 4 * (a + 323) at hb
  have hp : (137 : ZMod 137) = 0 := ZMod.natCast_self 137
  apply one_ne_zero (α := ZMod 137)
  linear_combination
    (35 * a ^ 8 - 30 * a ^ 6 + 3 * a ^ 5 - 44 * a ^ 4 - 26 * a ^ 3 + 24 * a ^ 2 - 48 * a + 63) * ha +
    (-31 * a ^ 8 - 29 * a ^ 7 - 12 * a ^ 6 + 20 * a ^ 5 - 27 * a ^ 4 + 40 * a ^ 3 + 67 * a ^ 2 -
      62 * a + 15) * hb -
    (-59317 * a ^ 17 - 172490752 * a ^ 16 - 222947691438 * a ^ 15 - 168115131621077 * a ^ 14 -
      81507932922198988 * a ^ 13 - 26352466812136453322 * a ^ 12 - 5682775622617298171560 * a ^ 11
      - 788554686230020911403696 * a ^ 10 - 63982446791075767029733928 * a ^ 9 -
      2329351082922200849481241688 * a ^ 8 - 2147422786219036479803904294 * a ^ 7 -
      838534903704363910011262699 * a ^ 6 + 1410377824211110592408142952 * a ^ 5 -
      1893704855778619221214368178 * a ^ 4 + 3064015722673714344429909532 * a ^ 3 +
      4779763178108651302088691172 * a ^ 2 - 4509165243715148243518842939 * a +
      1098331185249605009293087027) * hp

theorem extra {t : ℕ}
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    t ≠ 89 ∧ t ≠ 129 ∧ t ≠ 133 ∧ t ≠ 135 ∧ t ≠ 281 ∧ t ≠ 323 := by
  exact ⟨exclude_89 hs, exclude_129 hs, exclude_133 hs, exclude_135 hs, exclude_281 hs, exclude_323 hs⟩

theorem small {t : ℕ} (ht : 15 < t) (ho : Odd t)
    (hs : ∀ m : ℕ, Odd (m + 1) → ∀ p : ℕ, ∀ [Fact p.Prime], p - 1 ∣ m * (t * t) →
      ∃ a : ZMod p, a ^ (m + 1) = a ∧ (4 * (a + t)) ^ (m + 1) = 4 * (a + t)) :
    65 < t ∧ t ≠ 69 ∧ t ≠ 103 ∧ t ≠ 151 ∧ t ≠ 909 ∧ t ≠ 1083 ∧ t ≠ 5841 ∧ t ≠ 11919 ∧ t ≠ 18717 ∧ t ≠ 23791 ∧ t ≠ 30297 := by
  have hsmall : 65 < t := by
    by_contra h
    obtain ⟨n, rfl⟩ := ho
    have hn : 8 ≤ n := by omega
    have hn' : n ≤ 32 := by omega
    interval_cases n
    · exact exclude_17 hs rfl
    · exact exclude_19 hs rfl
    · exact exclude_21 hs rfl
    · exact exclude_23 hs rfl
    · exact exclude_25 hs rfl
    · exact exclude_27 hs rfl
    · exact exclude_29 hs rfl
    · exact exclude_31 hs rfl
    · exact exclude_33 hs rfl
    · exact exclude_35 hs rfl
    · exact exclude_37 hs rfl
    · exact exclude_39 hs rfl
    · exact exclude_41 hs rfl
    · exact exclude_43 hs rfl
    · exact exclude_45 hs rfl
    · exact exclude_47 hs rfl
    · exact exclude_49 hs rfl
    · exact exclude_51 hs rfl
    · exact exclude_53 hs rfl
    · exact exclude_55 hs rfl
    · exact exclude_57 hs rfl
    · exact exclude_59 hs rfl
    · exact exclude_61 hs rfl
    · exact exclude_63 hs rfl
    · exact exclude_65 hs rfl
  exact ⟨hsmall, exclude_69 hs, exclude_103 hs, exclude_151 hs, exclude_909 hs, exclude_1083 hs, exclude_5841 hs, exclude_11919 hs, exclude_18717 hs, exclude_23791 hs, exclude_30297 hs⟩

end ThueSmall

namespace ThueFour

/-- The two fifth-power equations have only the common root zero.
Clearing denominators in their Bézout identity gives the multiplier
53040 = 240 * 221. Neither factor vanishes in the indicated fields. -/
private lemma common_root {p : ℕ} [Fact p.Prime] (hp : 240 < p) (a : ZMod p)
    (ha : a ^ 5 = a) (hb : (4 * a - 1) ^ 5 = 4 * a - 1) : a = 0 := by
  have hd : (53040 : ZMod p) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 53040 p).mp hz
    rw [show (53040 : ℕ) = 240 * 221 by decide] at h
    rcases (Fact.out : p.Prime).dvd_mul.mp h with h | h
    · exact hp.not_ge (Nat.le_of_dvd (by decide) h)
    · have := Nat.le_of_dvd (by decide : 0 < 221) h
      omega
  have he : (53040 : ZMod p) * a = 0 := by
    linear_combination
      (-73728 * a ^ 3 + 38912 * a ^ 2 - 10240 * a - 51968) * ha +
      (72 * a ^ 3 + 52 * a ^ 2 + 30 * a + 67) * hb
  exact (mul_eq_zero.mp he).resolve_left hd

theorem four {t u v : ℕ} (ht : 65 < t) (ho : Odd t)
    (h : v ^ (t * t) = 4 * u ^ (t * t) + 4 * t ∨
      4 * u ^ (t * t) = v ^ (t * t) + 4 * t)
    (hp : (4 * t + 1).Prime) : 4 * t + 1 ∣ u := by
  let p := 4 * t + 1
  let : Fact p.Prime := ⟨hp⟩
  have hbound : 240 < p := by unfold p; omega
  have fixed (a : ZMod p) : (a ^ (t * t)) ^ 5 = a ^ (t * t) := by
    by_cases ha : a = 0
    · rw [ha, zero_pow (Nat.mul_pos ho.pos ho.pos).ne', zero_pow (by decide : 5 ≠ 0)]
    rw [← pow_mul, show t * t * 5 = (p - 1) * t + t * t by
      unfold p
      rw [Nat.add_sub_cancel]
      ring, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]
  have hc : 4 * (t : ZMod p) + 1 = 0 := by
    have e : ((4 * t + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    push_cast at e
    exact e
  have hu := fixed (u : ZMod p)
  have hv := fixed (v : ZMod p)
  have hz : (u : ZMod p) ^ (t * t) = 0 := by
    rcases h with h | h
    · have e := congrArg (Nat.cast : ℕ → ZMod p) h
      push_cast at e
      have hb : 4 * (u : ZMod p) ^ (t * t) - 1 = (v : ZMod p) ^ (t * t) := by
        linear_combination -e - hc
      exact common_root hbound _ hu (by rw [hb, hv])
    · have e := congrArg (Nat.cast : ℕ → ZMod p) h
      push_cast at e
      have hb : 4 * (-(u : ZMod p) ^ (t * t)) - 1 = -(v : ZMod p) ^ (t * t) := by
        linear_combination -e - hc
      have hodd : Odd 5 := ⟨2, rfl⟩
      apply neg_eq_zero.mp
      apply common_root hbound
      · rw [hodd.neg_pow, hu]
      · rw [hb, hodd.neg_pow, hv]
  exact (ZMod.natCast_eq_zero_iff u p).mp (eq_zero_of_pow_eq_zero hz)

end ThueFour

namespace ThueLift

private lemma lift_one {u p : ℕ} (hd : p ∣ u) (n : ℕ) :
    (u + 1) ^ n ≡ n * u + 1 [MOD p ^ 2] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    have hz : n * u ^ 2 ≡ 0 [MOD p ^ 2] :=
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) n).modEq_zero_nat
    calc
      _ = (u + 1) ^ n * (u + 1) := pow_succ _ _
      _ ≡ (n * u + 1) * (u + 1) [MOD p ^ 2] := ih.mul_right _
      _ = n * u ^ 2 + ((n + 1) * u + 1) := by ring
      _ ≡ 0 + ((n + 1) * u + 1) [MOD p ^ 2] := hz.add_right _
      _ = _ := zero_add _

private lemma upper (u n : ℕ) :
    (u + 1) * (u + 1) ^ n ≤ (u + 1) * u ^ n + n * (u + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_right (u + 1) ih
    have h₂ := Nat.mul_le_mul_right (u + 1)
      (Nat.pow_le_pow_left (Nat.le_succ u) n)
    rw [pow_succ, pow_succ]
    nlinarith

/-- A unit gap would give u = p*k with p dividing k+16. The resulting
lower bound on u makes the two consecutive powers too close. -/
theorem gap {t u : ℕ} (ht : 65 < t) (hp : (4 * t + 1).Prime) (hd : 4 * t + 1 ∣ u)
    (h : (u + 1) ^ (t * t) = 4 * u ^ (t * t) + 4 * t ∨
      4 * u ^ (t * t) = (u + 1) ^ (t * t) + 4 * t) : False := by
  let p := 4 * t + 1
  let N := t * t
  have hn : 2 ≤ N := by unfold N; nlinarith
  have he := lift_one hd N
  have hz : 4 * u ^ N ≡ 0 [MOD p ^ 2] :=
    (dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow u hn)) 4).modEq_zero_nat
  have hu : p ^ 2 ∣ N * u + p := by
    rcases h with h | h
    · have hmod : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have hnu : N * u ≡ 0 [MOD p] := (dvd_mul_of_dvd_right hd N).modEq_zero_nat
      have hbad : 1 ≡ 4 * t [MOD p] := by
        calc
          _ = 0 + 1 := (zero_add _).symm
          _ ≡ N * u + 1 [MOD p] := (hnu.add_right 1).symm
          _ ≡ (u + 1) ^ N [MOD p] := (he.of_dvd hmod).symm
          _ = 4 * u ^ N + 4 * t := h
          _ ≡ 0 + 4 * t [MOD p] := (hz.of_dvd hmod).add_right _
          _ = _ := zero_add _
      have hle := Nat.le_of_dvd (show 0 < 4 * t - 1 by omega) hbad.dvd'
      unfold p at hle
      omega
    · apply Nat.modEq_zero_iff_dvd.mp
      calc
        _ = N * u + 1 + 4 * t := by unfold p; omega
        _ ≡ (u + 1) ^ N + 4 * t [MOD p ^ 2] := he.symm.add_right _
        _ = 4 * u ^ N := h.symm
        _ ≡ 0 [MOD p ^ 2] := hz
  obtain ⟨k, hk⟩ := hd
  have hnk : p ∣ N * k + 1 := by
    rw [show N * u + p = p * (N * k + 1) by rw [hk]; unfold p; ring, pow_two] at hu
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hu
  have hk16 : p ∣ k + 16 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right p (p * k))).mpr
    rw [show p * (p * k) + (k + 16) = 16 * (N * k + 1) + p * (2 * k) by
      unfold p N
      ring]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hnk _) (dvd_mul_right _ _)
  have hklo := Nat.le_of_dvd (show 0 < k + 16 by omega) hk16
  unfold p at hklo
  have hbig : 2 * N ≤ u := by
    rw [hk]
    unfold N
    nlinarith [Nat.mul_le_mul_left t (show t ≤ k by omega)]
  have hupper : (u + 1) ^ N ≤ 2 * u ^ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u + 1 by omega)
    have h₁ := upper u N
    have h₂ := Nat.mul_le_mul_right ((u + 1) ^ N) (show 2 * N ≤ u + 1 by omega)
    nlinarith only [h₁, h₂]
  have hlt : 2 * t < u ^ N := by
    have hlarge : 2 * t < N := by unfold N; nlinarith
    exact hlarge.trans (Nat.lt_pow_self (by omega))
  change (u + 1) ^ N = 4 * u ^ N + 4 * t ∨ 4 * u ^ N = (u + 1) ^ N + 4 * t at h
  omega

end ThueLift

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1_H1_R1

open ThueAux

/-- Prime t. Only the first power of t divides 2^(t-1)-1. -/
def H1 : Prop :=
  ∀ t u v : ℕ, t.Prime → (2^(t-1)-1 : ℕ).factorization t = 1 →
    67 ≤ t → Odd t → Odd u → Even v → Nat.Coprime u v →
    Nat.Coprime (u*v) t → u < v → (t*t/2)*(v-u) < u →
    (¬ (2*t+1).Prime ∧ ¬ (6*t+1).Prime ∧ ¬ (8*t+1).Prime ∧
      ¬ (10*t+1).Prime ∧ ¬ (12*t+1).Prime) →
    (¬ (2*t^2+1).Prime ∧ ¬ (4*t^2+1).Prime ∧ ¬ (6*t^2+1).Prime ∧
      ¬ (8*t^2+1).Prime ∧ ¬ (10*t^2+1).Prime ∧ ¬ (12*t^2+1).Prime) →
    ((4*t+1).Prime → 4*t+1 ∣ u ∧ 3 ≤ v-u ∧ 3*(t*t/2) < u) →
    ¬ (v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)

/-- Composite t. Expose a prime factor a no larger than its cofactor b. -/
def H2 : Prop :=
  ∀ a b u v : ℕ, a.Prime → a ≤ b →
    let t := a*b
    (∀ p : ℕ, p.Prime → p ∣ t → t.factorization p = (2^(p-1)-1).factorization p) →
    (∀ d : ℕ, d ∣ t*t → (2*d+1).Prime → d ≤ 2*t+4 ∧ ∀ r : ℕ, t = d*r → d ≤ r+2) →
    67 ≤ t → Odd t → Odd u → Even v → Nat.Coprime u v →
    Nat.Coprime (u*v) t → u < v → (t*t/2)*(v-u) < u →
    (¬ (2*t+1).Prime ∧ ¬ (6*t+1).Prime ∧ ¬ (8*t+1).Prime ∧
      ¬ (10*t+1).Prime ∧ ¬ (12*t+1).Prime) →
    (¬ (2*t^2+1).Prime ∧ ¬ (4*t^2+1).Prime ∧ ¬ (6*t^2+1).Prime ∧
      ¬ (8*t^2+1).Prime ∧ ¬ (10*t^2+1).Prime ∧ ¬ (12*t^2+1).Prime) →
    ((4*t+1).Prime → 4*t+1 ∣ u ∧ 3 ≤ v-u ∧ 3*(t*t/2) < u) →
    ¬ (v^(t*t) = 4*u^(t*t) + 4*t ∨ 4*u^(t*t) = v^(t*t) + 4*t)

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1.H1 := by
  intro prime composite t u v ht ho hu hv hc hct huv hsize hfac hdiv he
  have hs := OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1.sieve he
  obtain ⟨hl,hn69,hn103,hn151,hn909,hn1083,hn5841,hn11919,hn18717,hn23791,hn30297⟩ :=
    ThueSmall.small ht ho hs
  obtain ⟨hn89,hn129,hn133,hn135,hn281,hn323⟩ := ThueSmall.extra hs
  have h67 : 67 ≤ t := by have := Nat.odd_iff.mp ho; omega
  have hl2 : ¬ (2*t+1).Prime := by
    intro hp
    have := (hdiv t (dvd_mul_right _ _) hp).2 1 (by simp)
    omega
  have hq2 : ¬ (2*t^2+1).Prime := by
    rw [pow_two]
    intro hp
    have := (hdiv (t*t) (dvd_refl _) hp).1
    nlinarith
  have lin : ¬ (2*t+1).Prime ∧ ¬ (6*t+1).Prime ∧ ¬ (8*t+1).Prime ∧
      ¬ (10*t+1).Prime ∧ ¬ (12*t+1).Prime := by
    exact ⟨hl2, cert1_6 hs hl (by rw [pow_one]), cert1_8 hs hl ho (by rw [pow_one]),
      cert1_10 hs hl ho (by rw [pow_one]) hn69 hn103 hn151 hn909 hn1083 hn5841 hn11919 hn18717 hn23791 hn30297,
      cert1_12 hs hl ho (by rw [pow_one]) hn89 hn129 hn133 hn135 hn281 hn323⟩
  have quad : ¬ (2*t^2+1).Prime ∧ ¬ (4*t^2+1).Prime ∧ ¬ (6*t^2+1).Prime ∧
      ¬ (8*t^2+1).Prime ∧ ¬ (10*t^2+1).Prime ∧ ¬ (12*t^2+1).Prime :=
    ⟨hq2, cert2_4 hs hl rfl, cert2_6 hs hl rfl, cert2_8 hs hl rfl,
      cert2_10 hs hl rfl, cert2_12 hs hl rfl⟩
  have four : (4*t+1).Prime → 4*t+1 ∣ u ∧ 3 ≤ v-u ∧ 3*(t*t/2) < u := by
    intro hp
    have hd := ThueFour.four hl ho he hp
    have hne : v ≠ u+1 := by
      rintro rfl
      exact ThueLift.gap hl hp hd he
    have hg : 3 ≤ v-u := by
      have := Nat.odd_iff.mp hu
      obtain ⟨w, hw⟩ := hv
      omega
    exact ⟨hd, hg, lt_of_le_of_lt (by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ hg) hsize⟩
  by_cases hp : t.Prime
  · have hw := (hfac t hp (dvd_refl t)).symm.trans hp.factorization_self
    exact prime t u v hp hw h67 ho hu hv hc hct huv hsize lin quad four he
  · have ha := Nat.minFac_prime (show t ≠ 1 by omega)
    have hb := Nat.minFac_le_div (show 0 < t by omega) hp
    have H := composite _ _ u v ha hb
    dsimp only at H
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd t)] at H
    exact H hfac hdiv h67 ho hu hv hc hct huv hsize lin quad four he

end OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H1_R1_H1_R1
