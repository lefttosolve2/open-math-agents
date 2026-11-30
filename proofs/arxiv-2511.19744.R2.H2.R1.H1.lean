import OMAReductions.R_arxiv_2511_19744_R2_H2_R1
import Mathlib

/-! Walk the first two generations `7, 13, 29, 43, 53, 79, 157, 547, 1093` of the 5-avoiding
closure of `{3}`: the first of them not dividing `n` is a Toda prime of `n`. If all divide `n`,
so does their product with `3` (they are pairwise coprime), contradicting the hypothesis. -/

open OMA.S_arxiv_2511_19744

lemma OMA.TodaR2H2.step {n p d : ℕ} (hp : p.Prime) (hodd : Odd p) (hpd : (p - 1) ∣ 4 * d)
    (hd : d ∣ n) (hpn : ¬ p ∣ n) : IsTodaPrime n p :=
  OMA.R_arxiv_2511_19744_R2.isTodaPrime_of hp hodd (hpd.trans (Nat.mul_dvd_mul_left 4 hd)) hpn

lemma OMA.TodaR2H2.cop {a p n : ℕ} (ha : a ∣ n) (hp : p ∣ n) (hc : Nat.Coprime a p) :
    a * p ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hc ha hp

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H2_R1.H1 := by
  intro n _ _ h3 _ _ hN
  by_contra hno
  push_neg at hno
  have T : ∀ p d : ℕ, p.Prime → Odd p → p ≠ 5 → (p - 1) ∣ 4 * d → d ∣ n → p ∣ n := by
    intro p d hp hodd h5 hpd hd
    by_contra hpn
    exact hno p h5 (OMA.TodaR2H2.step hp hodd hpd hd hpn)
  have h7 : 7 ∣ n := T 7 3 (by norm_num) (by decide) (by norm_num) (by norm_num) h3
  have h13 : 13 ∣ n := T 13 3 (by norm_num) (by decide) (by norm_num) (by norm_num) h3
  have d21 : 3 * 7 ∣ n := OMA.TodaR2H2.cop h3 h7 (by norm_num)
  have d273 : 3 * 7 * 13 ∣ n := OMA.TodaR2H2.cop d21 h13 (by norm_num)
  have h29 : 29 ∣ n := T 29 7 (by norm_num) (by decide) (by norm_num) (by norm_num) h7
  have h43 : 43 ∣ n := T 43 21 (by norm_num) (by decide) (by norm_num) (by norm_num) d21
  have h53 : 53 ∣ n := T 53 13 (by norm_num) (by decide) (by norm_num) (by norm_num) h13
  have h79 : 79 ∣ n := T 79 273 (by norm_num) (by decide) (by norm_num) (by norm_num) d273
  have h157 : 157 ∣ n := T 157 273 (by norm_num) (by decide) (by norm_num) (by norm_num) d273
  have h547 : 547 ∣ n := T 547 273 (by norm_num) (by decide) (by norm_num) (by norm_num) d273
  have h1093 : 1093 ∣ n := T 1093 273 (by norm_num) (by decide) (by norm_num) (by norm_num) d273
  apply hN
  have e1 := OMA.TodaR2H2.cop d273 h29 (by norm_num)
  have e2 := OMA.TodaR2H2.cop e1 h43 (by norm_num)
  have e3 := OMA.TodaR2H2.cop e2 h53 (by norm_num)
  have e4 := OMA.TodaR2H2.cop e3 h79 (by norm_num)
  have e5 := OMA.TodaR2H2.cop e4 h157 (by norm_num)
  have e6 := OMA.TodaR2H2.cop e5 h547 (by norm_num)
  exact OMA.TodaR2H2.cop e6 h1093 (by norm_num)
