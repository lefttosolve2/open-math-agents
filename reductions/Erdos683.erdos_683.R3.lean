import FormalConjectures.ErdosProblems.«683»

/-!
A marked position in the block n, n-1, ..., n-k+1 has some prime factor
above k. The key estimate works at every cutoff u. If a set S contains
all positions with a factor above u, then

    choose(n,k) ≤ n^(π(u) + |S|).

In particular, at height at least k^r the number of marked positions is
at least k - k/r - π(k). This estimate applies to subintervals as well.
For n ≥ k² every subinterval of length b ≥ 2 has at least b/2 - π(k)
marked positions, since n-d ≥ b² for d+b ≤ k. Distinct marked positions
have disjoint sets of prime factors above k.

The near branch uses a small multiplier of a prime. The far branch retains
the exact set of marked positions and the constraints at every scale.
The two exponents need not agree.
-/

namespace OMA.R_Erdos683_erdos_683_R3

open Finset
open scoped Nat.Prime

/-- A set S of positions covers all occurrences of primes above u.
The complete large-prime part of the binomial coefficient divides the
product at those positions, even when one prime occurs repeatedly. -/
theorem cover_dvd {n k u : ℕ} (hk : k ≤ n) (S : Finset ℕ) (hs : S ⊆ range k)
    (hc : ∀ i < k, ∀ p : ℕ, p.Prime → u < p → p ∣ n-i → i ∈ S) :
    n.choose k ∣ (∏ p ∈ Nat.primesLE u, p ^ (n.choose k).factorization p) *
      ∏ i ∈ S, (n-i) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  by_cases h : p ≤ u
  · apply dvd_mul_of_dvd_left
    exact (hp.pow_dvd_iff_dvd_ordProj (Nat.choose_pos hk).ne').mp hpa |>.trans
      (Finset.dvd_prod_of_mem (fun q => q ^ (n.choose k).factorization q)
        (Nat.mem_primesLE.mpr ⟨h,hp⟩))
  apply dvd_mul_of_dvd_right
  have hblock : p ^ a ∣ (∏ i ∈ range k \ S, (n-i)) * ∏ i ∈ S, (n-i) := by
    rw [Finset.prod_sdiff hs, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hpa _
  have hnot : ¬ p ∣ ∏ i ∈ range k \ S, (n-i) := by
    intro hd
    obtain ⟨i, hi, hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hi',hin⟩ := Finset.mem_sdiff.mp hi
    exact hin (hc i (Finset.mem_range.mp hi') p hp (by omega) hd')
  exact ((hp.coprime_iff_not_dvd.mpr hnot).pow_left a).dvd_of_dvd_mul_left hblock

theorem cover_bound {n k u : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range k)
    (hc : ∀ i < k, ∀ p : ℕ, p.Prime → u < p → p ∣ n-i → i ∈ S) :
    n.choose k ≤ n ^ (π u + S.card) := by
  have h₁ : 0 < ∏ p ∈ Nat.primesLE u, p ^ (n.choose k).factorization p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have h₂ : 0 < ∏ i ∈ S, (n-i) := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.sub_pos_of_lt ((Finset.mem_range.mp (hs hi)).trans_le hk)
  refine (Nat.le_of_dvd (Nat.mul_pos h₁ h₂) (cover_dvd hk S hs hc)).trans ?_
  rw [pow_add, ← Nat.primesLE_card_eq_primeCounting]
  exact Nat.mul_le_mul (Finset.prod_le_pow_card _ _ _ (fun _ _ => Nat.pow_factorization_choose_le hn))
    (Finset.prod_le_pow_card _ _ _ (fun i _ => Nat.sub_le n i))

theorem choose_lower {n k : ℕ} (hk : k ≤ n) : n ^ k ≤ k ^ k * n.choose k := by
  have hh : (∏ i ∈ range k, n * (k-i)) ≤ ∏ i ∈ range k, k * (n-i) := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm n k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hk) _
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_range,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  rw [mul_assoc, mul_comm (n.choose k)]
  exact hh

/-- At height at least k^r, the unmarked positions and the small primes
have a quantitative trade-off, for every cutoff u. -/
theorem density {n k u r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hr : k^r ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range k)
    (hc : ∀ i < k, ∀ p : ℕ, p.Prime → u < p → p ∣ n-i → i ∈ S) :
    r * k ≤ k + r * (π u + S.card) := by
  have h : n^k ≤ k^k * n^(π u + S.card) :=
    (choose_lower hkn).trans (Nat.mul_le_mul_left _ (cover_bound (by omega) hkn S hs hc))
  have hr' := Nat.pow_le_pow_left h r
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k r, pow_mul k r] at hr'
  have hbound : n ^ (r*k) ≤ n ^ (k + r*(π u + S.card)) := by
    rw [pow_add, mul_comm r (π u + S.card)]
    exact hr'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr k))
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp hbound

/-- The product of all positions left after marking the large primes
is bounded by k! times one factor of n for each possible small prime. -/
theorem unmarked_product {n k u : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range k)
    (hc : ∀ i < k, ∀ p : ℕ, p.Prime → u < p → p ∣ n-i → i ∈ S) :
    (∏ i ∈ range k \ S, (n-i)) ≤ k.factorial * n ^ (π u) := by
  have h₁ : 0 < ∏ p ∈ Nat.primesLE u, p ^ (n.choose k).factorization p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have h₂ : 0 < ∏ i ∈ S, (n-i) := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.sub_pos_of_lt ((Finset.mem_range.mp (hs hi)).trans_le hk)
  have hd := mul_dvd_mul (dvd_refl k.factorial) (cover_dvd hk S hs hc)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    ← Finset.prod_sdiff hs, ← mul_assoc] at hd
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) h₁) h₂) hd
  refine (Nat.le_of_mul_le_mul_right hh h₂).trans (Nat.mul_le_mul_left _ ?_)
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Finset.prod_le_pow_card _ _ _ (fun _ _ => Nat.pow_factorization_choose_le hn)

/-- A bound on any smooth subcollection of any subinterval. Neither the
positions outside T nor the primes occurring there enter the bound. -/
theorem smooth_subproduct {n k : ℕ} (hkn : k ≤ n)
    (d b u : ℕ) (T : Finset ℕ) (hb : 0 < b) (hdb : d+b ≤ k) (ht : T ⊆ range b)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n-(d+i) → p ≤ u) :
    (∏ i ∈ T, (n-(d+i))) ≤ b.factorial * (n-d) ^ (π u) := by
  have hc : ∀ i < b, ∀ p : ℕ, p.Prime → u < p → p ∣ n-d-i → i ∈ range b \ T := by
    intro i hi p hp hu hd
    refine mem_sdiff.mpr ⟨mem_range.mpr hi, fun hi' => hu.not_ge ?_⟩
    exact hs i hi' p hp (by rwa [← Nat.sub_sub])
  have h := unmarked_product (by omega) (by omega) _ Finset.sdiff_subset hc
  have hT : range b \ (range b \ T) = T := by
    ext i
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hi,hni⟩
      by_contra hn
      exact hni ⟨hi,hn⟩
    · intro hi
      exact ⟨ht hi,fun hh => hh.2 hi⟩
  rw [hT] at h
  simpa only [Nat.sub_sub] using h

/-- The forced density persists in every subinterval, not just globally. -/
theorem local_density {n k u : ℕ} (hkn : k ≤ n) (S : Finset ℕ)
    (hc : ∀ i < k, ∀ p : ℕ, p.Prime → u < p → p ∣ n-i → i ∈ S)
    (d b r : ℕ) (hb : 2 ≤ b) (hdb : d+b ≤ k) (hr : b^r ≤ n-d) :
    r*b ≤ b + r*(π u + ((range b).filter (fun i => d+i ∈ S)).card) := by
  apply density hb (by omega) hr _ (filter_subset _ _)
  intro i hi p hp hu hd
  exact mem_filter.mpr ⟨mem_range.mpr hi, hc (d+i) (by omega) p hp hu
    (by rwa [← Nat.sub_sub])⟩

theorem unique_position {n k p i j : ℕ} (hk : k ≤ n) (hi : i < k) (hj : j < k)
    (hkp : k < p) (h₁ : p ∣ n-i) (h₂ : p ∣ n-j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.le_of_dvd (show 0 < (n-i)-(n-j) by omega) (Nat.dvd_sub h₁ h₂)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < (n-j)-(n-i) by omega) (Nat.dvd_sub h₂ h₁)
    omega

/-- A composite entry in the short-height range has a proper divisor below k. -/
theorem short_split {x k : ℕ} (hx : 2 ≤ x) (h : x < k^2) (hc : ¬x.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ a < k ∧ 2 ≤ b ∧ a*b=x := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hx).mp hc
  have ha2 : 2 ≤ a := by
    by_contra! h'
    have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
    omega
  have hb2 : 2 ≤ b := by
    by_contra! h'
    have := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
    omega
  by_cases hak : a < k
  · exact ⟨a,b,ha2,hak,hb2,he⟩
  have hbk : b < k := by
    by_contra! h'
    have := Nat.mul_le_mul (le_of_not_gt hak) h'
    rw [pow_two] at h
    omega
  exact ⟨b,a,hb2,hbk,ha2,(mul_comm b a).trans he⟩

lemma interval_factor {n k i p : ℕ} (hn : k ≤ n) (hi : i < k)
    (hp : p.Prime) (hkp : k < p) (hd : p ∣ n-i) : p ≤ Erdos683.P n k := by
  have hblock : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact hd.trans (dvd_prod_of_mem (fun j => n-j) (mem_range.mpr hi))
  rw [Nat.descFactorial_eq_factorial_mul_choose, hp.dvd_mul, hp.dvd_factorial] at hblock
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hblock.resolve_left hkp.not_ge,(Nat.choose_pos hn).ne'⟩
  exact Finset.le_sup (f := id) hm

/-- Near the diagonal, look for a prime in a dilated interval
n-k < dp ≤ n with 2 ≤ d < k. All k entries are already composite. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 2 ≤ k → 2*k ≤ n → n < k^2 →
    (∀ i < k, ∃ a b : ℕ, 2 ≤ a ∧ a < k ∧ 2 ≤ b ∧ a*b=n-i) →
    ∃ p d : ℕ, p.Prime ∧ k < p ∧ 2 ≤ d ∧ d < k ∧ n-k < d*p ∧ d*p ≤ n ∧
      (k : ℝ) ^ (1+c) ≤ (p : ℝ)

/-- At large height S is exactly the set of positions with a prime above k.
Each such position has a private prime, all remaining positions are k-smooth,
and the displayed density obstruction holds at every location and scale. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 2 ≤ k → 2*k ≤ n → k^2 ≤ n →
    (∀ i < k, ¬ (n-i).Prime) →
    ∀ S : Finset ℕ, S ⊆ range k →
    (∀ i < k, ∀ p : ℕ, p.Prime → k < p → p ∣ n-i → i ∈ S) →
    (∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n-i ∧ ∀ j < k, p ∣ n-j → i=j) →
    (∀ d b r : ℕ, 2 ≤ b → d+b ≤ k → b^r ≤ n-d →
      r*b ≤ b + r*(π k + ((range b).filter (fun i => d+i ∈ S)).card)) →
    (∀ d b u : ℕ, ∀ T : Finset ℕ, 0 < b → d+b ≤ k → T ⊆ range b →
      (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n-(d+i) → p ≤ u) →
      (∏ i ∈ T, (n-(d+i))) ≤ b.factorial * (n-d) ^ (π u)) →
    ∃ i ∈ S, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n-i ∧ (k : ℝ) ^ (1+c) ≤ (p : ℝ)

theorem main : H1 → H2 → type_of% @Erdos683.erdos_683 := by
  classical
  rintro ⟨c,hc,near⟩ ⟨e,he,far⟩
  refine ⟨min c e, lt_min hc he, ?_⟩
  rintro n k ⟨hk,hkn⟩
  have hn : k ≤ n := by omega
  by_cases h1 : k = 1
  · subst k
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp' := interval_factor (i := 0) hn (by decide) hp hp.one_lt (by simpa using hd)
    have hP : 1 ≤ Erdos683.P n 1 := hp.one_lt.le.trans hp'
    apply (min_le_right _ _).trans
    simpa using (show (1 : ℝ) ≤ Erdos683.P n 1 by exact_mod_cast hP)
  have hk2 : 2 ≤ k := by omega
  by_cases htop : ∃ i < k, (n-i).Prime
  · obtain ⟨i,hi,hp⟩ := htop
    have hP := interval_factor hn hi hp (by omega) (dvd_refl _)
    apply (min_le_left _ _).trans
    exact_mod_cast (show n-k+1 ≤ Erdos683.P n k by omega)
  have hcomp : ∀ i < k, ¬(n-i).Prime := fun i hi hp => htop ⟨i,hi,hp⟩
  have finish (a : ℝ) (ha : min c e ≤ a) (i p : ℕ) (hi : i < k)
      (hp : p.Prime) (hkp : k < p) (hd : p ∣ n-i) (hpow : (k : ℝ)^(1+a) ≤ (p : ℝ)) :
      (k : ℝ)^(1+min c e) ≤ (Erdos683.P n k : ℝ) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.rpow_le_rpow_of_exponent_le hk' (add_le_add_right ha 1)).trans
      (hpow.trans (by exact_mod_cast interval_factor hn hi hp hkp hd))
  apply (min_le_right _ _).trans
  by_cases h : n < k^2
  · obtain ⟨p,d,hp,hkp,_,_,hl,hu,hpow⟩ :=
      near n k hk2 (by omega) h (fun i hi => short_split (by omega) (by omega) (hcomp i hi))
    exact finish c (min_le_left ..) (n-d*p) p (by omega) hp hkp
      (by rw [Nat.sub_sub_self hu]; exact dvd_mul_left p d) hpow
  let S := (range k).filter (fun i => ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n-i)
  have hs : S ⊆ range k := filter_subset _ _
  have hc' : ∀ i < k, ∀ p : ℕ, p.Prime → k < p → p ∣ n-i → i ∈ S :=
    fun i hi p hp hkp hd => mem_filter.mpr ⟨mem_range.mpr hi,p,hp,hkp,hd⟩
  have hu : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n-i ∧ ∀ j < k, p ∣ n-j → i=j := by
    intro i hi
    obtain ⟨p,hp,hkp,hd⟩ := (mem_filter.mp hi).2
    exact ⟨p,hp,hkp,hd,fun j hj => unique_position hn (mem_range.mp (hs hi)) hj hkp hd⟩
  obtain ⟨i,hi,p,hp,hkp,hd,hpow⟩ :=
    far n k hk2 (by omega) (by omega) hcomp S hs hc' hu (local_density hn S hc')
      (smooth_subproduct hn)
  exact finish e (min_le_right ..) i p (mem_range.mp (hs hi)) hp hkp hd hpow

end OMA.R_Erdos683_erdos_683_R3

