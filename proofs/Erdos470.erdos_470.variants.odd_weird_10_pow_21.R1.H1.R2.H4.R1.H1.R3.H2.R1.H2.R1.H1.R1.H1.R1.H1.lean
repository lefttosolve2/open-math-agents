import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
Partition the six prime divisors outside {3,5,7,11} into two triples.
For either triple, multiplying 1155 by its product gives a proper divisor.
Deficiency and σ(1155) = 2304 force each triple product above 10^9
by AM–GM on the three pairwise products.
-/

open Finset ArithmeticFunction

private lemma three_amgm (a b c : ℕ) (h : 0 < a + b + c) :
    27 * (a*b*c) ≤ (a+b+c)^3 := by
  have aux (x y z : ℕ) : 3 * (x*y+x*z+y*z) ≤ (x+y+z)^2 := by
    zify
    nlinarith only [sq_nonneg ((x:ℤ)-y), sq_nonneg ((x:ℤ)-z), sq_nonneg ((y:ℤ)-z)]
  apply Nat.le_of_mul_le_mul_right _ h
  calc
    _ = 9 * (3 * (a*b*(a*c) + a*b*(b*c) + a*c*(b*c))) := by ring
    _ ≤ 9 * (a*b+a*c+b*c)^2 := Nat.mul_le_mul_left _ (aux _ _ _)
    _ = (3 * (a*b+a*c+b*c))^2 := by ring
    _ ≤ ((a+b+c)^2)^2 := Nat.pow_le_pow_left (aux _ _ _) _
    _ = _ := by ring

private lemma large_triple (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 2304 * ((a+1)*((b+1)*(c+1))) < 2 * (1155 * (a*(b*c)))) :
    10^9 < a*(b*c) := by
  have hsum : 384 * (a*b+a*c+b*c) < a*(b*c) := by linarith
  have hbound : 27 * (a*(b*c))^2 ≤ (a*b+a*c+b*c)^3 := by
    convert three_amgm (a*b) (a*c) (b*c) (by positivity) using 1
    ring
  have ht : 384^3 * (27 * (a*(b*c))^2) < (a*(b*c))^3 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hbound)
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left hsum (by decide)
  have hh : 384^3 * 27 < a*(b*c) := by
    apply Nat.lt_of_mul_lt_mul_right (a := (a*(b*c))^2)
    nlinarith only [ht]
  omega

private def core : Finset ℕ := {3,5,7,11}

private lemma triple_bound {n : ℕ} (hn : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcard : n.primeFactors.card = 10) (hcore : core ⊆ n.primeFactors)
    (T : Finset ℕ) (hT : T ⊆ n.primeFactors \ core) (hc : T.card = 3) :
    10^9 < ∏ p ∈ T, p := by
  have hdis : Disjoint core T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hT h')).2 h
  have hsub : core ∪ T ⊆ n.primeFactors := union_subset hcore (hT.trans sdiff_subset)
  let d := ∏ p ∈ core ∪ T, p
  have hd : d ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd n)
  have hne : d ≠ n := by
    intro he
    have hh : d.primeFactors = core ∪ T :=
      Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (hsub hp))
    rw [he] at hh
    rw [hh, card_union_of_disjoint hdis, hc, show core.card = 4 by decide] at hcard
    omega
  have hs : sigma 1 d < 2 * d := by
    have hd' := hdef d (Nat.mem_properDivisors.mpr ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩)
    unfold Nat.Deficient at hd'
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have sig (p : ℕ) (hp : p.Prime) : sigma 1 p = p+1 := by
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) hp
  have hsig : sigma 1 d = ∏ p ∈ core ∪ T, (p+1) := by
    rw [show d = ∏ p ∈ core ∪ T, p from rfl,
      isMultiplicative_sigma.map_prod_of_subset_primeFactors n _ hsub]
    exact prod_congr rfl fun _ hp => sig _ (Nat.prime_of_mem_primeFactors (hsub hp))
  rw [hsig] at hs
  unfold d at hs
  rw [prod_union hdis, prod_union hdis, show (∏ p ∈ core, (p+1)) = 2304 by decide,
      show (∏ p ∈ core, p) = 1155 by decide] at hs
  have hpos (p : ℕ) (hp : p ∈ T) := Nat.pos_of_mem_primeFactors (mem_sdiff.mp (hT hp)).1
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
  simp [hab, hac, hbc] at hs ⊢
  exact large_triple a b c (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp)) hs

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn ho _ hdef h3 hcard _ h5 h7 h11
  exfalso
  have hcore : core ⊆ n.primeFactors := by
    intro p hp
    simp [core] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, ho.pos.ne'⟩
  let S := n.primeFactors \ core
  have hs : S.card = 6 := by
    rw [show S = n.primeFactors \ core from rfl, card_sdiff_of_subset hcore, hcard,
        show core.card = 4 by decide]
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
  have hu : (S \ T).card = 3 := by rw [card_sdiff_of_subset hT, hs, hc]
  have hb := triple_bound ho.pos hdef hcard hcore
  have hb1 := hb T hT hc
  have hb2 := hb (S \ T) sdiff_subset hu
  have hp : 10^9 * 10^9 ≤ ∏ p ∈ S, p := by
    rw [← prod_sdiff hT (f:=fun p => p)]
    exact Nat.mul_le_mul hb2.le hb1.le
  have hle := Nat.le_of_dvd ho.pos (Nat.prod_primeFactors_dvd n)
  rw [← prod_sdiff hcore (f:=fun p => p), show (∏ p ∈ core, p) = 1155 by decide] at hle
  change (∏ p ∈ S, p) * 1155 ≤ n at hle
  omega
