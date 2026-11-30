import OMAReductions.R_oeis_a220554_R1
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

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≤ 638))) || decide (0 < (2 * n - ((e % 360 : ℕ))) ∧ ((e % 360 : ℕ)) + (2 * n - ((e % 360 : ℕ))) = 2 * n ∧ ((e % 360 : ℕ)).Prime ∧ (2 * ((e % 360 : ℕ)) + 1).Prime ∧ ((((e % 360 : ℕ)) - 1) ^ 2 + (2 * n - ((e % 360 : ℕ))) ^ 2).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 360 637 1295520592088325656498516759606093928005500448229456032269972671222639611159328393618359546847644336349403512501276064139407367282816607089268586208181019072198088083718136544352462183740760505002890492548761995626841010768080004079920963555447013360513898133034003596402609556284088158801244885473679902682411332691403415143045585272183815910133986578420598313811679528082955765043215099543276364407111990210156266465560775464920933704355107208588354534880574670582159255241906830634340565494816988939176631779863280341675102954300459555704522137673697718220318556392955136778477867451161679262735608020917171962101734739191556447818347055503542157333969771922128426963940260211471204028062178567824250784601927386235481905099834217259826847781126277163136272369943147906884830208054254236764772868741523097427097166740773394617802597695105296058398507689138613587978362912517363086297747754539181963139871464832807934893259069717681938794316723474818630423791802345213693051240364717710415456796602943467663068917961114979157062172988808290728242902409979432403772381192926166161095584728616455551224922970185894870369967630459316835966363209702998217991642159040903173020632614917178425520645661962215635930304630564694009329778501875904142040707367994671833491718916866884002425672861290564981686559977400356486959441842221333030150734242435311074186674488855953694601895731776654390218509483694617161629959302300168494526657126403755108428362623019688051192307758090036606761865412954093789824054395816448249068704950264882817423516778058519858046440942768443527551828697817797764532832826775108429624285257402742212547922 2 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a220554_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have := goWS _ _ _ _ _ hgo (n - 2) (by omega)
    rwa [show 2 + (n - 2) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
