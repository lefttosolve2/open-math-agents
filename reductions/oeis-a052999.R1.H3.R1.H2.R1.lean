import OMAReductions.R_oeis_a052999_R1_H3_R1
import Mathlib

/-!
# Reducing decimal prime companions to the least prime in each digit class

The reduction treats six and seven nonzero digits together. For larger digit
counts, it suffices to find a partner for the least prime in each multiset.
A digit-frequency vector bounds how many of these representatives can be
at most X. Combined with an elementary dyadic lower bound for the number
of primes, this shows that the exceptional primes have relative density zero.
The remaining existence problem for every exceptional candidate is open.

The conjecture was proposed by Sean A. Irvine in OEIS A052999 (2021).
The formal prime-count estimate below is shared with our A214926.R1.H1 proof.
Prepared with AI assistance using Codex for @thesky1231.
-/




/-!
# A square-root lower bound on the number of primes between n and 2n

Ramanujan established the divergence of π(x) − π(x/2) in *A proof of Bertrand's
postulate*, Journal of the Indian Mathematical Society 11 (1919), 181–182.
Here we keep the contribution of primes above n in the Erdős central-binomial
argument to get an explicit square-root bound. The small-prime estimate adapts
Mathlib.NumberTheory.Bertrand, copyright 2020 Patrick Stevens, licensed under
Apache 2.0, by Patrick Stevens and Bolton Bailey. The explicit fourth-root
estimates below use only integer inequalities. The final theorem gives the
Ramanujan-prime thresholds needed by @perturbedmuffin's reduction.
-/

namespace DyadicPrimeCount
open Nat Finset

private theorem binomial_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt + ((2*n).primeCounting - n.primeCounting)) *
      4^(2*n/3) := by
  let small := (Finset.range (2*n/3+1)).filter Nat.Prime
  let large := primesLE (2*n) \ primesLE n
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hdis : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro p h hl
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp h
    have hp₀ := Finset.mem_range.mp hp
    have hg := (Finset.mem_sdiff.mp hl).2
    exact hg (mem_primesLE.mpr ⟨by omega,hp'⟩)
  have hsub : small ∪ large ⊆ Finset.range (2*n+1) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hs | hl
    · have h := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      exact Finset.mem_range.mpr (by omega)
    · have h := (mem_primesLE.mp (Finset.mem_sdiff.mp hl).1).1
      exact Finset.mem_range.mpr (by omega)
  have hdec : n.centralBinom = (∏ p ∈ small, f p) * ∏ p ∈ large, f p := by
    rw [← Finset.prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    apply (Finset.prod_subset hsub ?_).symm
    intro p hp hnot
    change p ^ n.centralBinom.factorization p = 1
    by_cases hprime : p.Prime
    · have hp₂ := Finset.mem_range.mp hp
      have hlnot := Finset.notMem_union.mp hnot
      have hleft : 2*n/3 < p := by
        by_contra! h
        exact hlnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩)
      have hright : p ≤ n := by
        by_contra! hg
        apply hlnot.2
        refine Finset.mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨by omega,hprime⟩,?_⟩
        exact fun z => hg.not_ge (mem_primesLE.mp z).1
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hright (by omega),
        pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have hpos : 1 ≤ 2*n := by omega
  have hlo : ∏ p ∈ small, f p ≤ (2*n)^(2*n).sqrt * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not small (· ≤ Nat.sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      have hc : (Finset.Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by simp
      apply le_trans _ hc.le
      apply Finset.card_le_card
      intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le,h2⟩
    · refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hhi : ∏ p ∈ large, f p ≤ (2*n)^large.card := by
    exact (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*n from
      Nat.pow_factorization_choose_le (by omega))).trans_eq (Finset.prod_const _)
  have hc : large.card = (2*n).primeCounting - n.primeCounting := by
    rw [Finset.card_sdiff_of_subset, primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
    intro p hp
    obtain ⟨hle,hp⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨by omega,hp⟩
  rw [hdec, ← hc, pow_add]
  calc
    _ ≤ ((2*n)^(2*n).sqrt * 4^(2*n/3)) * (2*n)^large.card := Nat.mul_le_mul hlo hhi
    _ = _ := by ac_rfl

/-- Each dyadic interval (n,2n] contains more than floor(sqrt(2n)) primes at and above 2^27. -/
theorem sqrt_lt_primeCount (n : ℕ) (hn : 2^27 ≤ n) :
    (2*n).sqrt < (2*n).primeCounting - n.primeCounting := by
  by_contra! hbad
  let s := (2*n).sqrt
  let u := s.sqrt
  have hu : 128 ≤ u := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    norm_num at hn ⊢
    omega
  have hsu : s < (u+1)^2 := Nat.lt_succ_sqrt' _
  have hns : 2*n < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hu4 : u^4 ≤ 2*n := calc
    _ = (u^2)^2 := by ring
    _ ≤ s^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ 2*n := Nat.sqrt_le' _
  have hn4 : 2*n ≤ 2^(4*u) := calc
    _ ≤ (s+1)^2 := hns.le
    _ ≤ ((u+1)^2)^2 := Nat.pow_le_pow_left hsu _
    _ = (u+1)^4 := by ring
    _ ≤ (2^u)^4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := u)) _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hsmax : s ≤ 4*(u^2) := by nlinarith [Nat.mul_self_le_mul_self (show u+1 ≤ 2*u by omega)]
  have hbudget : 4*u*(1+s+((2*n).primeCounting-n.primeCounting)) ≤ 2*(n-2*n/3) := by
    change (2*n).primeCounting-n.primeCounting ≤ s at hbad
    have h₁ : 1+s+((2*n).primeCounting-n.primeCounting) ≤ 9*u^2 := by
      nlinarith [Nat.le_mul_of_pos_left u (by omega : 0<u)]
    have h₂ : 108*u^3 ≤ u^4 := by
      simpa only [show u^4 = u^3*u by ring, mul_comm (u^3) u, mul_comm (u^3) 108] using
        Nat.mul_le_mul_right (u^3) (show 108 ≤ u by omega)
    have h₃ := Nat.mul_le_mul_left (4*u) h₁
    have h₄ : 3*(4*u*(1+s+((2*n).primeCounting-n.primeCounting))) ≤ 2*n := by
      nlinarith only [h₃,h₂,hu4]
    omega
  have hpow : (2*n)^(1+s+((2*n).primeCounting-n.primeCounting)) ≤ 2^(2*(n-2*n/3)) :=
    (Nat.pow_le_pow_left hn4 _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hbudget)
  have hn₂ : 2 ≤ n := by norm_num at hn; omega
  have hup := binomial_bound n (by norm_num at hn; omega)
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hprod : n*n.centralBinom ≤ 4^n := calc
    _ ≤ (2*n) * ((2*n)^(s+((2*n).primeCounting-n.primeCounting))*4^(2*n/3)) :=
      Nat.mul_le_mul (by omega) hup
    _ = (2*n)^(1+s+((2*n).primeCounting-n.primeCounting))*4^(2*n/3) := by
      rw [show 1+s+((2*n).primeCounting-n.primeCounting) =
              (s+((2*n).primeCounting-n.primeCounting))+1 by omega, pow_succ]; ac_rfl
    _ ≤ 2^(2*(n-2*n/3))*4^(2*n/3) := Nat.mul_le_mul_right _ hpow
    _ = 4^n := by
      rw [pow_mul, show (2:ℕ)^2=4 by decide, ← pow_add]
      congr 1; omega
  omega

end DyadicPrimeCount

namespace PrimeDigitDensity

/-- A numerical polynomial bound dominates the number of possible digit signatures. -/
theorem polynomial_below_two_pow (d : ℕ) (hd : 128 ≤ d) : (d+2)^10 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have ratios : 32*(d+3) ≤ 33*(d+2) := by omega
    have raised := Nat.pow_le_pow_left ratios 10
    rw [Nat.mul_pow,Nat.mul_pow] at raised
    have coeff : (33:ℕ)^10 ≤ 2*32^10 := by decide
    have bound : 32^10*(d+3)^10 ≤ 32^10*(2*(d+2)^10) := calc
      _ ≤ 33^10*(d+2)^10 := raised
      _ ≤ (2*32^10)*(d+2)^10 := Nat.mul_le_mul_right _ coeff
      _ = _ := by ring
    have growth : (d+3)^10 ≤ 2*(d+2)^10 :=
      Nat.le_of_mul_le_mul_left bound (by decide)
    calc
      (d+1+2)^10 = (d+3)^10 := rfl
      _ ≤ 2*(d+2)^10 := growth
      _ ≤ 2*(2^d) := Nat.mul_le_mul_left _ ih
      _ = 2^(d+1) := by rw [pow_succ,Nat.mul_comm]

/-- For decimal scale d, the proof of Ramanujan-prime growth gives at least 2^d primes. -/
theorem many_primes (x d : ℕ) (hd : 128 ≤ d) (hx : 10^d ≤ x) : 2^d ≤ x.primeCounting := by
  have nlarge : 2^27 ≤ 4^d := (by decide : 2^27 ≤ 4^14).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 14 ≤ d))
  have dy := DyadicPrimeCount.sqrt_lt_primeCount (4^d) nlarge
  have square : (2^d)^2 ≤ 2*(4^d) := calc
    _ = 4^d := by rw [← pow_mul, Nat.mul_comm d 2, pow_mul]; rfl
    _ ≤ _ := by omega
  have hroot := Nat.le_sqrt'.mpr square
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ d)
  have xbig : 2*(4^d) ≤ x := by
    apply le_trans _ hx
    have h4 := Nat.pow_le_pow_left (by decide : 4 ≤ 10) e
    rw [he, Nat.add_comm 1 e, pow_succ, pow_succ]
    omega
  have count := Nat.monotone_primeCounting xbig
  omega

/-- At every scale after 10^128 the exceptional fraction is at most 1/(d+2). -/
theorem relative_bound {E x d : ℕ} (hd : 128 ≤ d) (hx : 10^d ≤ x)
    (signatures : E ≤ (d+2)^9) : (d+2)*E ≤ x.primeCounting :=
  calc
    _ ≤ (d+2)*(d+2)^9 := Nat.mul_le_mul_left _ signatures
    _ = (d+2)^10 := by ring
    _ ≤ 2^d := polynomial_below_two_pow d hd
    _ ≤ _ := many_primes x d hd hx

/-- The epsilon formulation of relative density zero, stated using integer counts. -/
theorem relative_density_zero {E : ℕ → ℕ}
    (signatures : ∀ d x : ℕ, x < 10^(d+1) → E x ≤ (d+2)^9) :
    ∀ m : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x → m * E x ≤ x.primeCounting := by
  intro m
  refine ⟨10^(max 128 m),?_⟩
  intro x hx
  have hx0 : x ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^(max 128 m)) hx)
  let d := Nat.log 10 x
  have hd : max 128 m ≤ d := (Nat.le_log_iff_pow_le (by decide) hx0).mpr hx
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  have bot := Nat.pow_log_le_self 10 hx0
  have hc := relative_bound (show 128 ≤ d by have := le_max_left 128 m; omega)
      (show 10^d ≤ x from bot) (signatures d x top)
  exact (Nat.mul_le_mul_right _ (show m ≤ d+2 by have := le_max_right 128 m; omega)).trans hc

end PrimeDigitDensity



namespace ExceptionalDigitCounts
open OMA.S_oeis_a052999 (nonzeroDigits sameNonzeroDigits)


private theorem countBound {D p : ℕ} (hp : p < 10^D) (d : ℕ) :
    (nonzeroDigits p).count d < D+1 := by
  have hlen := (Nat.digits_length_le_iff (b := 10) (k := D) (by decide) p).mpr hp
  have hf := List.length_filter_le (fun d : ℕ => d ≠ 0) (Nat.digits 10 p)
  have hc : (nonzeroDigits p).count d ≤ (nonzeroDigits p).length := List.count_le_length
  change (nonzeroDigits p).length ≤ (Nat.digits 10 p).length at hf
  omega

private theorem notMem_outside {p d : ℕ} (hd : d = 0 ∨ 10 ≤ d) :
    d ∉ nonzeroDigits p := by
  intro h
  obtain ⟨hm,hn⟩ := List.mem_filter.mp h
  have hp : d < 10 := Nat.digits_lt_base (by decide) hm
  have hn' : d ≠ 0 := of_decide_eq_true hn
  omega



/-- At most one least-prime representative is possible per digit signature. -/
theorem representatives_le {X D : ℕ} (hX : X < 10^D) (S : Finset ℕ)
    (members : ∀ p ∈ S, p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → p ≤ q) :
    S.card ≤ (D+1)^9 := by
  classical
  let key (p : {p // p ∈ S}) (i : Fin 9) : Fin (D+1) :=
    ⟨(nonzeroDigits p.val).count (i.val+1),
      countBound ((members p.val p.property).1.trans_lt hX) _⟩
  have inj : Function.Injective key := by
    intro p q h
    apply Subtype.ext
    have hp := (members p.val p.property).2
    have hq := (members q.val q.property).2
    have hs : sameNonzeroDigits p.val q.val := by
      apply List.perm_iff_count.mpr
      intro d
      by_cases hd : d = 0 ∨ 10 ≤ d
      · rw [List.count_eq_zero_of_not_mem (notMem_outside hd : d ∉ nonzeroDigits p.val),
            List.count_eq_zero_of_not_mem (notMem_outside hd : d ∉ nonzeroDigits q.val)]
      · let i : Fin 9 := ⟨d-1, by omega⟩
        have hEq := congrArg Fin.val (congrFun h i)
        change (nonzeroDigits p.val).count (d-1+1) =
          (nonzeroDigits q.val).count (d-1+1) at hEq
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hEq
    exact (hp.2 q.val hq.1 hs).antisymm (hq.2 p.val hp.1 hs.symm)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    (Fintype.card_le_of_injective key inj)



/-- Any collection of primes without companions obeys the same signature bound. -/
theorem exceptions_le {X D : ℕ} (hX : X < 10^D) (S : Finset ℕ)
    (members : ∀ p ∈ S, p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p) :
    S.card ≤ (D+1)^9 := by
  apply representatives_le hX S
  intro p hp
  obtain ⟨hle, hprime,unique⟩ := members p hp
  exact ⟨hle,hprime,fun q hq hs => (unique q hq hs).symm.le⟩

/-- At every large decimal scale the possible exceptional fraction is at most 1/(d+2). -/
theorem exception_fraction_bound {d X : ℕ} (lo : 10^d ≤ X) (up : X < 10^(d+1))
    (hd : 128 ≤ d) (S : Finset ℕ)
    (members : ∀ p ∈ S, p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p) :
    (d+2)*S.card ≤ X.primeCounting :=
  PrimeDigitDensity.relative_bound hd lo (exceptions_le up S members)

/-- For each positive precision m, every sufficiently long initial interval
contains at most one exceptional prime per m primes. -/
theorem exception_relative_density_zero (S : ℕ → Finset ℕ)
    (members : ∀ X p, p ∈ S X → p ≤ X ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → m*(S X).card ≤ X.primeCounting := by
  apply PrimeDigitDensity.relative_density_zero
  intro d x hx
  exact exceptions_le hx (S x) (members x)

end ExceptionalDigitCounts


namespace ExceptionalDigitCounts
open OMA.S_oeis_a052999 (sameNonzeroDigits)

/-- Convert an integer-count density estimate into the ordinary relative-density limit. -/
theorem limit_of_count_estimate {E : ℕ → ℕ}
    (bound : ∀ m : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x → m * E x ≤ x.primeCounting) :
    Filter.Tendsto (fun x : ℕ => (E x : ℝ) / (x.primeCounting : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have mpos : (0:ℝ) < m := lt_trans (one_div_pos.mpr he) hm
  obtain ⟨X,hX⟩ := bound m
  refine ⟨max X 2,?_⟩
  intro n hn
  have n2 : 2 ≤ n := (le_max_right X 2).trans hn
  have countPos : 0 < n.primeCounting := lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2)
      (Nat.monotone_primeCounting n2)
  have cpos : 0 < (n.primeCounting : ℝ) := by exact_mod_cast countPos
  have count := hX n ((le_max_left X 2).trans hn)
  have casted : (m:ℝ)*(E n : ℝ) ≤ n.primeCounting := by exact_mod_cast count
  have small : (E n : ℝ)/(n.primeCounting : ℝ) ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ cpos mpos).2
    simpa [mul_comm] using casted
  have eps : 1/(m:ℝ) < ε := by
    apply (div_lt_iff₀ mpos).2
    simpa only [mul_comm] using (div_lt_iff₀ he).mp hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt small eps

open Classical in
/-- The set of all exceptional primes, divided by the number of primes up to X,
has limit zero. There is no digit-count bound in this statement. -/
theorem all_exceptional_primes_relative_density_zero :
    Filter.Tendsto (fun X : ℕ =>
      ((((Finset.range (X+1)).filter (fun p : ℕ =>
        p.Prime ∧ ∀ q : ℕ, q.Prime → sameNonzeroDigits p q → q = p)).card : ℕ) : ℝ)
        / (X.primeCounting : ℝ)) Filter.atTop (nhds 0) := by
  classical
  apply limit_of_count_estimate
  apply exception_relative_density_zero
  intro X p hp
  have h := Finset.mem_filter.mp hp
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h.1),h.2⟩

end ExceptionalDigitCounts


namespace OMA.R_oeis_a052999_R1_H3_R1_H2_R1

open OMA.S_oeis_a052999

/-- Complete both intermediate digit counts, allowing any number of zeros. -/
def H1 : Prop := ∀ n : ℕ, 22 < n → 6 ≤ (nonzeroDigits (prime n)).length →
  (nonzeroDigits (prime n)).length ≤ 7 →
  ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

/-- Among primes with at least eight nonzero digits it suffices to find a
companion for the least prime of each nonzero-digit multiset. -/
def H2 : Prop := ∀ n : ℕ, 22 < n → 8 ≤ (nonzeroDigits (prime n)).length →
  (∀ q : ℕ, q.Prime → sameNonzeroDigits (prime n) q → prime n ≤ q) →
  ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

theorem main : H1 → H2 → OMA.R_oeis_a052999_R1_H3_R1.H2 := by
  intro middle least n hn length
  by_cases h : (nonzeroDigits (prime n)).length ≤ 7
  · exact middle n hn length h
  by_cases representative : ∀ q : ℕ, q.Prime → sameNonzeroDigits (prime n) q → prime n ≤ q
  · exact least n hn (by omega) representative
  · push Not at representative
    obtain ⟨q,hq,hperm,hsmall⟩ := representative
    exact ⟨q,hq,hsmall.ne,hperm⟩

end OMA.R_oeis_a052999_R1_H3_R1_H2_R1

