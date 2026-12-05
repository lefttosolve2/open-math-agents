import OMAReductions.R_oeis_a037020_R1

-- Step oeis-a037020.R1.H1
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

def P (n e : ℕ) : Bool := decide (¬ ((8 ≤ n) ∧ (Even n) ∧ (n ≤ 1000))) || decide (Nat.Prime e ∧ Nat.Prime (n - e) ∧ e ≠ n - e ∧ n = e + (n - e))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hgo0 : goW P 74 500 22628192064350700177641964851987296426542007156624028423737141369009861855594128514527735080817653392779429682879583704790689489676439964037596261551120733404516289261783226749413592920526664314239286383676826463614669687350112993129345573970063796897763512466603374675295832667954165158851047049124966999704805363279338273302686438901999183637665350623029192175808828732409580471162198778105110832386168564984139701694061593071032843476927259763916065684657134701424541050909602943860205718017290283539937737534944398785304100295129166507113989613877762313139653033960023655583300160612303600737518852602960198061791929290441089885211722804878467868251621802468377032036798690994818972705667853115455393667704151219709117924565056662065257599801853450551712546457983296712144588590070758964937666271304516084824896235283334600294700033306653318824286835061003479700282429538838480161879238862770349769937996254286675186227692480831 8 = true := by
  decide +kernel

theorem ch0 (n : ℕ) (h1 : 8 ≤ n) (h2 : n < 508) : ∃ e, P n e = true := by
  have := goWS _ _ _ _ _ hgo0 (n - 8) (by omega)
  rwa [show 8 + (n - 8) = n by omega] at this

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hgo1 : goW P 74 500 137820049235013752112700454877164970676033880643788269457750127172564742863484847863759124529333852028739514851222768160487775457749403422326410915275029650717579220750790177363981915255673280185695524064787926073771944616671946782092125317860649877660590699419366850933291279718163832845621874657394083611839617781487198821831207207489636075696745133877867382264445873070993521184640399715611279098895530206876854021218596099490630721693566657286367861906525312025545152515593677659157779435160759322434798372933335536131950599815645211629728507913940279578161353967749902120143028216759812985253351642698975572821314858650441273893638947928758561553177855066941992567684395583450391150236020122952082472143966906572093034387819549650611013550196118469856608330574590209029584208686710622820303892189999266278183360767184225725657127103665436592595380582334415999567295496638960685315547837122139023571901806051890774321 508 = true := by
  decide +kernel

theorem ch1 (n : ℕ) (h1 : 508 ≤ n) (h2 : n < 1008) : ∃ e, P n e = true := by
  have := goWS _ _ _ _ _ hgo1 (n - 508) (by omega)
  rwa [show 508 + (n - 508) = n by omega] at this

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a037020_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have hc : (8 ≤ n ∧ n < 508) ∨ (508 ≤ n ∧ n < 1008) := by omega
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · exact ch0 n a b
    · exact ch1 n a b
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
