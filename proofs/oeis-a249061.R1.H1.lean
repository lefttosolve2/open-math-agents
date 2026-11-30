import OMAReductions.R_oeis_a249061_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((n ≤ 999))) || decide (0 < ((e % 89 : ℕ)) ∧ (n + ((e % 89 : ℕ)) * (((e % 89 : ℕ)) + 1) / 2).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 89 900 38304402010125263617639050609454117565943181937215808475740618238174386264526111085460725735800218175454393539862428900690885430714510375477896112640447771061016437676003482718814228743240194181002195144580043870162072004742980570897646780087216427665617385328802517177159858026560221895127536281394666783547008510313048699281983036341725199972986329435160468612130485876518295157109191482501197151716633317884198932421266354450900876973274039010535435660954737748115611485059059076278127825536758197634875134886975462312739413848653621359596910887544390873463360975884042772098192889897730698669195930060540769466871775430544720398461256827699250771940820826763007480886214178361269281055134909135549939276136056265348043051637606272080042996984075128350852304978378298855956441526833310830240480748430131964333265735205000984910427529440985787739466903254259358513564582698964160440167453413811367611699441791572434252159465058966723431870084837848292832720414397280743114308900572690972372487064182659823423782099529180888531508616648921920195532189040016256208264853001412851970586036182995180626933816536711909505901406359534667464226846954227517780128433989573486742269514816180085898383739862603690213872461938244478927324561307165229020000643044561698467725776394322061486255581970763865939511377927761090479902228936410759531015124409554306832591733348363137568092330098238846908067142728399615592499419969478185197975846293276883903502363836867626635172923417692896836702181590313161945041618242480195844688589686928144370199584898214333391513886464887633456810802624089422687751410892255257173913560778962296182735767931914732183137825960558659990671187002172278688946122434785380142528905832602339851090844544773258774676250158665226244905924 0 = true ∧ goW P 89 100 39612854873889668200402597413122450158451472227990063862441579633742496896943271220719381137027567168293624967691584989519486967933233370496484550761206431762530372897557906810494620227605987551 900 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a249061_R1.H1 := by
  intro n h0_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 900
    · have := goWS _ _ _ _ _ hgo.1 (n - 0) (by omega)
      rwa [show 0 + (n - 0) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 900) (by omega)
      rwa [show 900 + (n - 900) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd h0_ he
  · exact ⟨_, he⟩
