import OMAReductions.R_oeis_a230252_R1
import Mathlib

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

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≤ 890))) || decide (0 < ((e % 555 : ℕ)) ∧ 0 < (n - ((e % 555 : ℕ))) ∧ ((e % 555 : ℕ)) + (n - ((e % 555 : ℕ))) = n ∧ (2 * ((e % 555 : ℕ)) + 1).Prime ∧ (((e % 555 : ℕ)) ^ 2 + ((e % 555 : ℕ)) + 1).Prime ∧ ((n - ((e % 555 : ℕ))) ^ 2 + (n - ((e % 555 : ℕ))) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 555 889 128526626104224683804778837654976281177232819673643077013187206534402696074593829510600065104604300644001772225986347800879839583511506698027366750669884274598606458136672644604268713902435544491120850269517053264146161092739843304399976304652939882919796942207649575137502963227609410741349016261954119305308254271300278445088731345463602406377171439504259653340063745030017196425315503886567222300550905872458576246441997659245209417471784268162951272251873634464154867827382336981724196701558676649124505699109128151207990051689705483250749022923216164019621947792398020534138247292082841013786568650434681631941859710858780157693885661606942684822873851748806710255269454926417572175590621168755083201240385440372545233044427385815594619706011411708041782726982444363003821065445197006543699558258298886310192621389498446486692000702816203065050751510601756673627765006572059560176326657746642055425164823786729840061775817364906307672611805098444727171240454832580954717686831087637379752309254272290722956417449504590069317797473973292132590488321100326863577486796355533207371890590767740560896502887649547564212937716729104492674386300183501110743222459318493451110716180822125712899655900616538490602693524931272058306311402999283848838387310836268443511716989396263701079368533148042620606578047773121874848462230703666512382778977211339732316420065251571773485737973733996745826244166079649725441871272066993796651645820752270126481495443933123322418550939380570739720004011826276733482106649769456074700679705617173164142501840012784215335304377788036671481085174644272993678731352849546366066271960842142940578680616446160679751570388993080698374412514407072785920019961685177916054190899888045810572994605872717773450324076975734933198915277531891393841782896773172880061633685049131091343087956504772823228881163818342993612734490441846878564375716384701541471813945563993592545105959757136045011034842939303087925187340578733341289139517727947343128311285449038907285324016237087064283373201095704416123056056505699873135300519923078423476278594012217462206362011907088315190012539299664488127120350525945116418635055953364451033240013645861798922427758893798725025394198121476984047887325039362254785652351269401752433942074952064135587530547445319617416987288580534221051893463287966899154357740839925032125460826300009382568556048357589361198466208230868405353258819899419735720496085344863487729914420771994718679229456 2 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a230252_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have := goWS _ _ _ _ _ hgo (n - 2) (by omega)
    rwa [show 2 + (n - 2) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
