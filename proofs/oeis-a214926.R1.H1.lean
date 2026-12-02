import OMAReductions.R_oeis_a214926_R1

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

theorem OMA.solution : OMA.R_oeis_a214926_R1.H1 := by
  intro k
  refine ⟨2 * (k^2 + 2^27), fun x hx => ?_⟩
  have hh : k^2 + 2^27 ≤ x/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    simpa only [Nat.mul_comm 2] using hx)
  have hn : 2^27 ≤ x/2 := (Nat.le_add_left _ _).trans hh
  have hb := DyadicPrimeCount.sqrt_lt_primeCount (x/2) hn
  have hk : k ≤ (2*(x/2)).sqrt := Nat.le_sqrt'.mpr
    (((Nat.le_add_right _ _).trans hh).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have ht : (2*(x/2)).primeCounting ≤ x.primeCounting :=
    Nat.monotone_primeCounting (by omega)
  omega
