import OMAReductions.R_OeisA227923_conjecture_4_R1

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

def P (n e : ℕ) : Bool := decide (¬ ((n > 1) ∧ (n ≤ 1001))) || decide (0 < ((e % 411 : ℕ)) ∧ 0 < (n - ((e % 411 : ℕ))) ∧ ((e % 411 : ℕ)) + (n - ((e % 411 : ℕ))) = n ∧ (6 * ((e % 411 : ℕ)) - 1).Prime ∧ (12 * ((e % 411 : ℕ)) - 1).Prime ∧ (6 * (n - ((e % 411 : ℕ))) - 1).Prime ∧ (6 * (n - ((e % 411 : ℕ))) + 5).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 411 900 13975172173676629010477474296410912440650412658630789504838434856946330778339896576454168769974933226920788663495899782311573373539506988565620871689394268751803952289852519531123983549011466651619611618724352684250787222910134010812461633024639007155309681883543444737502647641680356240819852119098745273481271048025263395944417956840289322919156609176053842161814492137931421567584545753081091323630126920422144689166888687461286972194329278539279130335677454304981078427376564965438624584176395885409769258843191391072997283953310647069098878817508268081475863995904063372427167247131407233846685551244148973343377162463001151767861249089472262848759048322558612633341733045742337594736810902188217751857975796591394206210427214265420064140416161073828393474817137676233242399544717863278849503089085366028027660908583903342324449677630279603556408162638101311251117867625688391782503511529418739295805287772378192179441234574888059009540782488149802284951685542733500824249127093001855218224621264383380563799965305148053556163686429283156459667916400171760184468829857573385962849067336803245214190972690215360511438276164225415717281881204198146375312483573415140292492245391018752876922212576422859539514407938040800028981803044755349177884072473126702183225963808256802430692126181744593856712851681874012834007826258523723528062377175498321564058696606508256839191751909677947835684304864685286574318779109184002740898966288724974802870237111813976991634452481776714564194976255004586535433947034490682166537462297938870130036282357430209877999711716754381722418623777170950018220387271329096927677790314103488636642141256931687091141794553054066043931966517184200724104177751295830955848823318834698291111285388705188491046811682590772791190362371001198967359328484006259034317938159605306922817237308328850209754983758219629796895370858983109404801399601641716616589464644615785121502762607387353147441461840051804359872563950406016040367873031965560772533111454841214559239878898467739456243503016962455482220769902841600934006886146125347766641632173966983994588030496104570220190047266535017504478889278034823613873124815045979953435354902621307732831817165510509533447163205726593047202919651190123486090872924227780277948193660366993341884630220000484680981304968213839870269742687334280404562749985679175595619283805463151867067347626 2 = true ∧ goW P 411 100 24031109408003121223683261910862923799578810727727792046934386816638252458902154363279957615050283387073961014597041697826496992206270726961249238361471729736391716393214648992858238074651373217021709904508795543862200493439766464704283734137721369956519490114 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 902
    · have := goWS _ _ _ _ _ hgo.1 (n - 2) (by omega)
      rwa [show 2 + (n - 2) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 902) (by omega)
      rwa [show 902 + (n - 902) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
