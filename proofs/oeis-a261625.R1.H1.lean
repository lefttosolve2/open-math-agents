import OMAReductions.R_oeis_a261625_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≤ 1001))) || decide (((e % 110 : ℕ)).Prime ∧ ((e % 110 : ℕ)) ≤ n ∧ ((((e % 110 : ℕ)) - 1) * n + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 110 900 1145189601277993660164884437993428241862015062518558315305674273239595987045398642248183318465551271418939533775670144611385853814416927144826943482317400702506421291038131825593408930710857151698470160275280957100021440579576038778226560568679837901427688563965742772840673798679569234946460176112895557552984710788090452547599348235393140108457737594214526578362476978484854323124086211662510941737319828022234143070494846654782318502557907373800735136160411464470598866196105027003930538394184360234594587815227158169143988678697334674189161301335939153362272398119888965071701262092347663104488144350851133028633379789302909715793071225357302675226696610242259496059019056639198434035529960313399941093558079502293302709970630847155303060936563447671367647902554554456184936134712305618712324390755396360692874191294688303222507630851239042303574674177030351592885176796216741754548310011532134444233761435985511277309472176161149228827629623558118759281101470101465160437293674953880198445086644047923864836115523110418782776083375389883641471317769946182865492398296920909696582496766867576566268508594195630286595502252318962505123924573958006098731740110131484662578439552732040325339526287689409131861457847318262954196768035878906573625532133402299368454586536010879293801121114781251265422487067312563142996023390603633385659778753219240117371660081133345458731084010531344494584750301692906573204469707554656944660830772256858504218871109552126272010015048868906992757771561551145986348191602143515909106759091000811103684964216709251047601722283056211060969245852961496003491941875021806595549223763701078520274210413863771804016211267394669675842682012503714406927608382328253993292032286266346234814591180745930952880501824497417858280168781764022649384399085845998342725421219405524970014722641101993421674395379835337532 2 = true ∧ goW P 110 100 38156069730335103242700247878381730300758238710083302826129821119608108538292988395860961701343363719135057333220549464651237616848255338177771376654713353952112105533373628627750601654967040591709574057 902 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a261625_R1.H1 := by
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
  · exact ⟨_, he⟩
