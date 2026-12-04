import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1
import Mathlib

/-!
# Conjecture 2 of OEIS A7918 (Firoozbakht), range 11 ≤ p ≤ 3000

For every prime `p` with `11 ≤ p ≤ 3000` there is a prime `q > p` with
`q < p + (log p)²`.

Reduction credit: @dogaozden (`OeisA7918.conjecture2.R1.H2.R1`, which builds
on @mbilenko03's `OeisA7918.conjecture2.R1`).

## Method

For every `n` in `[11, 3000]` the gap `d = nextPrime n - n` to the next prime
(sieve-computed) is packed base-64 into nine dyadic block tables — one per
`k = Nat.log 2 n`, block `k` covering `[2 ^ k, 2 ^ (k + 1))` — each verified
by `decide +kernel`. Every table entry additionally checks
`d * 10 ^ 6 < 480249 * k ^ 2` and primality of `n + d` by bounded trial
division (`pl 30`, odd divisors `m ≤ 63`, `63 ^ 2 > 3001 ≥ n + d`).

Since `2 ^ k ≤ p` gives `log p ≥ k * log 2 > k * 693 / 1000`
(`Real.log_two_gt_d9`), we get
`(log p) ^ 2 ≥ (693 * k / 1000) ^ 2 = 480249 * k ^ 2 / 10 ^ 6 > d`,
so `q = p + d < p + (log p) ^ 2`.
-/

namespace OMA.A7918h1

def pl : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [pl] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pB (x : ℕ) : Bool := Nat.blt 2 x && Nat.blt 0 (x % 2) && pl 30 x 3

theorem pB_sound {x : ℕ} (h : pB x = true) : x.Prime := by
  simp only [pB, Bool.and_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
  by_contra hp
  have h2 := Nat.minFac_prime (show x ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
  have hd := Nat.minFac_dvd x
  have hodd : x.minFac % 2 = 1 := by
    rcases h2.eq_two_or_odd with h3 | h3
    · rw [h3] at hd; omega
    · exact h3
  rcases Nat.eq_or_lt_of_le h2.two_le with h3 | h3
  · omega
  · exact pl_sound _ _ _ h.2 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

/-- Packed gap table: `go c B N n = true` asserts that for each of the `c`
consecutive values `n'` starting at `n`, the base-64 digit `d` of `N`
satisfies `0 < d`, `d * 10 ^ 6 < B` and `pB (n' + d) = true`. -/
def go : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | c + 1, B, N, n =>
      (Nat.blt 0 (N % 64) && Nat.blt ((N % 64) * 1000000) B && pB (n + (N % 64)))
        && go c B (N / 64) (n + 1)

theorem goS : ∀ c B N n, go c B N n = true → ∀ i, i < c →
    ∃ d, 0 < d ∧ d * 1000000 < B ∧ pB (n + i + d) = true := by
  intro c
  induction c with
  | zero => intro B N n h i hi; omega
  | succ c ih =>
    intro B N n h i hi
    simp only [go, Bool.and_eq_true, Nat.blt_eq] at h
    rcases i with _ | i
    · exact ⟨N % 64, h.1.1.1, h.1.1.2, h.1.2⟩
    · obtain ⟨d, hd0, hdB, hdpB⟩ := ih B (N / 64) (n + 1) h.2 i (by omega)
      refine ⟨d, hd0, hdB, ?_⟩
      rw [show n + (i + 1) + d = n + 1 + i + d by omega]
      exact hdpB

set_option maxRecDepth 100000 in
theorem hgo3 : go 5 (480249 * 3 * 3) 34357314 11 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo4 : go 16 (480249 * 4 * 4) 7447592385208614432038457473 16 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo5 : go 32 (480249 * 5 * 5) 400125393553652095955518591744836662867356557162477793541 32 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo6 : go 64 (480249 * 6 * 6) 2472552826477576210332136154413987474510205157358113555625643737851746942447598998654106348124332032009743453130883 64 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo7 : go 128 (480249 * 7 * 7) 49677449527750483560435075020172490950823977583110233275629549941261679120597392866785803426652005253688929320502504445121896879559422307109246987971977071394454884335470421962288690423229179665594452029016428719463794003435589763 128 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo8 : go 256 (480249 * 8 * 8) 383194807321826646242563185794397643672922087852876298601281536537447196804980479045824647148241676435864553251328160641361924363589630513436860172538695637183209819512771703489879621929656862168304072279669356181602486473574324026647856527444722428795285167100728722492573081600728939260200035258907586162967678019029018613958616865988471653894434846832748676845129391511010959210858346689818666792054832205382168835760053997832198508899151862735848802425524609 256 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo9 : go 512 (480249 * 9 * 9) 739187973038696137097422858259624625652581353003874932662426533206879568589105704801328658476182770780246989108473353121569998964340329284384276836651855048863898365544887344312727010470685852239057006993193492445990810052264682526674459515321455261220657440442665125409239020156552704395788831314853801962980112028750136712978921955611957437877576659104866202318935970170882510167605138473285735210719001263251630719171575050630312045766425740043343306451402595123571138543776228244130319813222744110506448777740692656353702555751328992151640400860709688536600441744149773949469423394830797334351120254252727835279662074918792633017496576257136054775648355153770515250630991064953721044839015358363052204291190330292205877109638936069535191195548915670910386390375393368997983197800737499229068616259509383006378331710053835366409254280391057683597712836440086705266900761863040857171218667267543156731374693328095853179401 512 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo10 : go 1024 (480249 * 10 * 10) 3222934434448277409064910860620589705084844255351138585212305597290256140208395418420185484855139674316763327753528973252013905391938298083420623814392517214159261493473576825896445124393606577670110301588535681071549812053452190280790433353212111560962330007881486373747177376862196309355866893822224793134444927119831121323762560691563974846257050712731755877338061705595349038530711371671283389649386322580356574766866641744385617285945336503811261200338572444156125867779523275376159500645742753676632699010225700443930092145838016462244645022291836452581668156767282560535249594573130964425664890700711413630535421320477419773649255739103751063350801850678002147877887213018623603748875009705755847275363516534840400404145476674783189442624723144105662489432219789495551932507240710459721981895656664035438153231783074202032907277397667148865699936209046577515629464811665247265063445539365002675976771258774935324550818858619478582598094540419856534250693433679361190704524823815683292708575372932966957030746109103315570656487486586136162653260240466416413349284188485263022901627638601024388363541409438783956856326054392515578828676598945249890615186097723773967589549057135035303372110239170954813236716464152076342592948120996850830807056452970871446688448693697539327945857942059110157769882014576226985469526818342950628155216512734618733699706021687245668641737515332185391947848383721662845725791577204206266687816595685571131198557317334298918897364415315542059522321399317514442905633567360120154266554436672226076644363358641875383123105541565834652076203406262766897099535569154631283017042321409130896076614144338007316088678378559060417327356353886855579995950543458131279186787477287586521366879608046334036993836973807977356695746810903345820129775318963421485099012144683196822628336652897016995011261354633111954678694826375 1024 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem hgo11 : go 953 (480249 * 11 * 11) 3139100984239792621143666968922674304938456081909228156527417211747451017089121738869858692407021012949077229004793115549019958570447992677855510252982045528679138598936961703901614377897979217906723045968073204983903172638772877424379441501771133515588977738712622042089430683746960553523439505645214567516988510094527941995714163618973266053507116351170309826332572297980994385505499767669427524333304033943824150127227521393834495830800337896435827127909301584654854394215540188829971280811009117859177226501727972908949739809285248227284745281293573503577404495770646369518851292656701666774728406186772425197598561266005905709094418018467475617253720126562413431984823915455645195356962666881938301644264197977903425035080981568787124914791831861756189438251118381533296304301655568341211076015393077469322626713498888650117021609226761778996336231103537154794648103903583490326261422345283128715648198268695287877318578526438738922663444623368568475559156705189582927164140940017012263774441739558514866976246265251452311541386128151173244550995123172998783856865398444515188096334892881216090758712702958377393589913346565975655845641476203446941415411553981173295730760964533490794551410138662974902961788676127532549465580833190021713684039552000841223762524584290477603735214179237327567601441261070318649151957310137689639198336069260317993285069302698592144667351728163525167266710400202377893146161202687933766255911059365652169346498245585997232296672412058489705364885973384896894332268521247841457989042255008278740380814249558857044488346118245984610963839592944171302468706740002752632438304276399192924047718290619891550530457199545453565061434085246988979335551405956175734350054390271514876599349509 2048 = true := by
  decide +kernel

/-- Analytic finish: a gap `d` with `d * 10 ^ 6 < 480249 * k ^ 2` and a prime
witness at `p + d` yields a prime `q = p + d` with `q < p + (log p) ^ 2`,
given `2 ≤ p` and `2 ^ k ≤ p`. -/
theorem final (p d k : ℕ) (hp : 2 ≤ p) (h2k : 2 ^ k ≤ p)
    (hd0 : 0 < d) (hdB : d * 1000000 < 480249 * k * k)
    (hdpB : pB (p + d) = true) :
    ∃ q, q.Prime ∧ p < q ∧ (q : ℝ) < (p : ℝ) + Real.log p ^ 2 := by
  have hl2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hpR : (0 : ℝ) < (p : ℝ) := by have := hp; positivity
  have hkn : (0 : ℝ) ≤ (k : ℕ) := by positivity
  have hck : (0 : ℝ) ≤ (693 / 1000 : ℝ) * (k : ℕ) := by positivity
  have h2kR : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast h2k
  have hlogpow : Real.log ((2 : ℝ) ^ k) = (k : ℕ) * Real.log 2 := by
    rw [Real.log_pow]
  have hmono : Real.log ((2 : ℝ) ^ k) ≤ Real.log p :=
    Real.log_le_log (by positivity) h2kR
  have hlogp : (693 / 1000 : ℝ) * (k : ℕ) ≤ Real.log p := by
    rw [hlogpow] at hmono
    nlinarith [hl2, hkn]
  have hlogpos : (0 : ℝ) < Real.log p := Real.log_pos (by exact_mod_cast (by omega : (1 : ℕ) < p))
  have hdR : (d : ℝ) < (693 / 1000 : ℝ) * (k : ℕ) * ((693 / 1000 : ℝ) * (k : ℕ)) := by
    have hdBR : (d : ℝ) * 1000000 < (480249 : ℝ) * (k : ℝ) * (k : ℝ) := by
      exact_mod_cast hdB
    nlinarith [hdBR]
  have h1 : (693 / 1000 : ℝ) * (k : ℕ) * ((693 / 1000 : ℝ) * (k : ℕ))
      ≤ Real.log p * Real.log p := by
    nlinarith [hlogp, hlogpos, hck]
  refine ⟨p + d, pB_sound hdpB, by omega, ?_⟩
  have hq : ((p + d : ℕ) : ℝ) = (p : ℝ) + (d : ℝ) := by push_cast; ring
  rw [hq]
  nlinarith [h1, hdR, hlogpos]

end OMA.A7918h1

open OMA.A7918h1 in
theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H2_R1.H1 := by
  intro p hp h11 h4e18 h3000
  have h2k : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hlt : p < 2 ^ (Nat.log 2 p + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    simpa using this
  have hk3 : 3 ≤ Nat.log 2 p := by
    have h8 : (8 : ℕ) ≤ p := by omega
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by simpa using h8)
  have hk11 : Nat.log 2 p ≤ 11 := by
    have h4096 : p < 2 ^ 12 := by omega
    have := Nat.log_lt_of_lt_pow (by omega) h4096
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 p = k := ⟨_, rfl⟩
  rw [hk] at h2k hlt hk3 hk11
  interval_cases k
  · -- k = 3: block [11, 15]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo3 (p - 11) (by omega)
    rw [show 11 + (p - 11) + d = p + d by omega] at hdpB
    exact final p d 3 (by omega) h2k hd0 hdB hdpB
  · -- k = 4: block [16, 31]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo4 (p - 16) (by omega)
    rw [show 16 + (p - 16) + d = p + d by omega] at hdpB
    exact final p d 4 (by omega) h2k hd0 hdB hdpB
  · -- k = 5: block [32, 63]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo5 (p - 32) (by omega)
    rw [show 32 + (p - 32) + d = p + d by omega] at hdpB
    exact final p d 5 (by omega) h2k hd0 hdB hdpB
  · -- k = 6: block [64, 127]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo6 (p - 64) (by omega)
    rw [show 64 + (p - 64) + d = p + d by omega] at hdpB
    exact final p d 6 (by omega) h2k hd0 hdB hdpB
  · -- k = 7: block [128, 255]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo7 (p - 128) (by omega)
    rw [show 128 + (p - 128) + d = p + d by omega] at hdpB
    exact final p d 7 (by omega) h2k hd0 hdB hdpB
  · -- k = 8: block [256, 511]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo8 (p - 256) (by omega)
    rw [show 256 + (p - 256) + d = p + d by omega] at hdpB
    exact final p d 8 (by omega) h2k hd0 hdB hdpB
  · -- k = 9: block [512, 1023]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo9 (p - 512) (by omega)
    rw [show 512 + (p - 512) + d = p + d by omega] at hdpB
    exact final p d 9 (by omega) h2k hd0 hdB hdpB
  · -- k = 10: block [1024, 2047]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo10 (p - 1024) (by omega)
    rw [show 1024 + (p - 1024) + d = p + d by omega] at hdpB
    exact final p d 10 (by omega) h2k hd0 hdB hdpB
  · -- k = 11: block [2048, 3000]
    obtain ⟨d, hd0, hdB, hdpB⟩ := goS _ _ _ _ hgo11 (p - 2048) (by omega)
    rw [show 2048 + (p - 2048) + d = p + d by omega] at hdpB
    exact final p d 11 (by omega) h2k hd0 hdB hdpB
