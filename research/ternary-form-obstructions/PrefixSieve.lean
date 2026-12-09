import CompressedSieve
import ResidualPrimePool

namespace TernaryObstructions
open Finset

/-- Prefix indices left after removing every selected congruence at primes
up to the small-prime cutoff. Index i corresponds to z = 2i+1. -/
def prefixSurvivors (n X y : ℕ) (P : Finset ℕ) : Finset (Fin X) :=
  univ.filter fun i => ∀ p ∈ P, p ≤ y → ¬ n ≡ 125*(1+2*i.val)^2 [MOD p]

/-- If the whole prefix is covered, a larger prime must account for each
surviving row. Its two root classes hit at most two rows per period. -/
theorem prefix_survivor_bound {n X y : ℕ} {P : Finset ℕ} (hy : 0 < y)
    (primes : ∀ p ∈ P, p.Prime ∧ p%4=3)
    (cover : ∀ i : Fin X, ∃ p ∈ P, n ≡ 125*(1+2*i.val)^2 [MOD p]) :
    (prefixSurvivors n X y P).card ≤
      (P.filter fun p => y < p).card * (2*(X/y+1)) := by
  classical
  let S := prefixSurvivors n X y P
  let Q := P.filter fun p => y < p
  let hit (i : Fin X) (p : ℕ) := n ≡ 125*(1+2*i.val)^2 [MOD p]
  have lower (i : Fin X) (hi : i ∈ S) : 1 ≤ (Q.bipartiteAbove hit i).card := by
    obtain ⟨p,hp,occurs⟩ := cover i
    have survive := (mem_filter.mp hi).2
    have more : y < p := lt_of_not_ge (fun le => survive p hp le occurs)
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,more⟩,occurs⟩⟩
  have upper (p : ℕ) (hp : p ∈ Q) : (S.bipartiteBelow hit p).card ≤ 2*(X/y+1) := by
    obtain ⟨inP,large⟩ := mem_filter.mp hp
    obtain ⟨prime,mod4⟩ := primes p inP
    have odd : ¬p ∣ 2 := fun h => by
      have := Nat.prime_two.eq_one_or_self_of_dvd p h
      omega
    have five : ¬p ∣ 125 := fun h => by
      have d := prime.dvd_of_dvd_pow (show p∣5^3 from h)
      have := Nat.prime_five.eq_one_or_self_of_dvd p d
      omega
    have count := progression_cap (n:=n) (a:=1) (d:=2) (L:=X) prime odd five
    have sub : S.bipartiteBelow hit p ⊆ univ.filter (fun i : Fin X => hit i p) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    have div := Nat.div_le_div_left (a:=X) large.le hy
    exact (card_le_card sub).trans (count.trans (by omega))
  simpa [S,Q,nsmul_eq_mul] using Finset.card_nsmul_le_card_nsmul (R:=ℕ) hit lower upper

/-- A missing representation at every admissible coordinate of a prefix
produces the precise congruence-cover hypothesis for its actual prime pool. -/
theorem prefix_cover_of_missing {n X : ℕ}
    (fits : ∀ i : Fin X, 125*(1+2*i.val)^2 ≤ n)
    (missing : ∀ i : Fin X, ¬∃ x y : ℕ, n=x^2+y^2+125*(1+2*i.val)^2) :
    ∀ i : Fin X, ∃ p ∈ oddValuationPrimes n, n ≡ 125*(1+2*i.val)^2 [MOD p] := by
  intro i
  let z := 1+2*i.val
  have fit : 125*z^2 ≤ n := fits i
  have bad : ¬∃ x y : ℕ, n-125*z^2=x^2+y^2 := by
    rintro ⟨x,y,eq⟩
    exact missing i ⟨x,y,by change n=x^2+y^2+125*z^2; omega⟩
  rw [Nat.eq_sq_add_sq_iff] at bad
  push Not at bad
  obtain ⟨p,factor,inert,exponent⟩ := bad
  have oddZ : Odd z := ⟨i.val,by dsimp [z]; omega⟩
  refine ⟨p,mem_oddValuationPrimes.mpr ⟨Nat.prime_of_mem_primeFactors factor,inert,z,oddZ,fit,
    Nat.not_even_iff_odd.mp exponent⟩,?_⟩
  exact ((Nat.modEq_iff_dvd' fit).mpr (Nat.dvd_of_mem_primeFactors factor)).symm

end TernaryObstructions
