import OMAReductions.R_mo_509825_R1

-- Step mo-509825.R1.H1
-- Credit: @markgoho

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((2 < n) ∧ (n ≤ 1000))) || decide (0 < (e % 30) ∧ (e % 30) < n ∧ 0 < (e / 30) ∧ (e / 30) < n ∧ ((e % 30), (e / 30)) ≠ (1, 1) ∧ ((e % 30) * n + (e / 30)).Prime ∧ ((e / 30) * n + (e % 30)).Prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hgo0 : goW P 900 500 4924540303618892577354231134872030813967438550894682435554482478232603057918613389081075488096057303391542063624077085062233785431977735852786720148688624501255331799070766253749041606653884922435092823544853887204777993463577340554742567699975846990272884724717809678496889949456204577390369724871129604216056024555883977092291404718304273666349534038981991241776252081695827233909575545901649763596037642454014498708212905722416407679877455249481273358405757796979267328780744029202664715401920062664732318222844029017433099278673250455043206153120979174369322491068724273719013244059404579253597856959264299142574154377710432868159518250683723185083224348968801139842543754800932521046799206318695602316203318311999460324232132321612590067883050476552971930485183109287835191511350722938530472340795053029933803023794712240282544031916455838261759882191770208301260421194826493490321685595471035717670245052713396867629435488332060719913006430887296123918628046704929865332909265415233593183739325963129909365077902319589489915822444571960694453452026361474290848428717917307443393143029651271283699329005590918620657355753252848265474071281508026897650123687204589580416674437049446343290631150778151208974606511960964020905204894234655898542377193333129502631209584185587184170112723617208637530275709858013605728870430159387642785919423684522237260971297652789871411812445140962169087968134843302282388228334067637313975691022364217118740361600103237996335044488228491961 3 = true := by
  decide +kernel

theorem ch0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 503) : ∃ e, P n e = true := by
  have := goWS _ _ _ _ _ hgo0 (n - 3) (by omega)
  rwa [show 3 + (n - 3) = n by omega] at this

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hgo1 : goW P 900 500 4917800591039334493366072771082225587056071040055105668401333858013872226896868222224559769010021692593149884757102630609749830047643050516235299907654433822960225771509928681256666143328462358878917927334318336962230266920921290025195430907000936164374945711845060634962183033972469132492506921754970136370748452740876883150847202482016766401810976253975860297023667156313822489146403416577865622371914227959467393820447109737646044346232458391270161186030895192100318889727445030752013482429377241027679778456732751140274814129409171104365208160603866984838193924712459405177291333745383661621985311858824479164054977492379091731581463024959479194618188987713495392991528840258335742324359646112744020783835429883986647077251475179582293375564065210672427758908213202990953992609117559236309074172506119183484302926136933042744730382544684451850414045003864266500075684692277848236250959881089113742652687918981705563934529904639901026863823403430139650691308649412986131499977106992774567479336744049781038657147842481731924035129521744291514300699027413705688716058006723597258504840223204543428582955932504575570925462340460722653192716591008162679321992124448220590388458903954850061116157287898927242949950368718616709928474976133152206660736370769621645567390975635406084473765400813426270337397169825235249483182931955724386285518296720149992995783239931157890130727104692196891783599052209633839608471691939986701033635462704574985539802111989172536836399455992 503 = true := by
  decide +kernel

theorem ch1 (n : ℕ) (h1 : 503 ≤ n) (h2 : n < 1003) : ∃ e, P n e = true := by
  have := goWS _ _ _ _ _ hgo1 (n - 503) (by omega)
  rwa [show 503 + (n - 503) = n by omega] at this

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_mo_509825_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have hc : (3 ≤ n ∧ n < 503) ∨ (503 ≤ n ∧ n < 1003) := by omega
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · exact ch0 n a b
    · exact ch1 n a b
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
