import Research.CubefullVaryingExponents
import Research.PolynomialPrimeSquareClasses
import Research.PrimeProgressionSieve

/-! Prime factors of multiplicity one in polynomial values. Only a divergent
sum of reciprocals of primes with a simple root is needed. An integer simple
root gives this hypothesis, including for polynomials with repeated factors
elsewhere. -/

open Finset Polynomial

namespace CubeCheck.Density

def fewSimpleValues (f : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {n | ∃ P : Finset ℕ, P.card ≤ k ∧ SquarefullAway P (f n)}

/-- Sieve a function using local obstructions on a set of primes with divergent
reciprocal sum. Different inputs can have different exceptional prime sets. -/
theorem few_simple_values_zero_density (f : ℕ → ℕ) (k : ℕ) (primes : Set Nat.Primes)
    (mass : ∀ C : ℝ, ∃ B : Finset Nat.Primes,
      (∀ p ∈ B, p ∈ primes) ∧ C < ∑ p ∈ B, (1 : ℝ) / p)
    (localClasses : ∀ p ∈ primes, ∃ H : Finset (ZMod (p.val ^ 2)),
      H.card = p.val - 1 ∧ ∀ n : ℕ, (n : ZMod (p.val ^ 2)) ∈ H →
        p.val ∣ f n ∧ ¬ p.val ^ 2 ∣ f n) :
    UniformBlockDensity.ZeroDensity (fewSimpleValues f k) := by
  classical
  let hits (p : Nat.Primes) : Finset (ZMod (p.val ^ 2)) :=
    if hp : p ∈ primes then (localClasses p hp).choose else ∅
  have spec (p : Nat.Primes) (hp : p ∈ primes) :
      (hits p).card = p.val - 1 ∧ ∀ n : ℕ, (n : ZMod (p.val ^ 2)) ∈ hits p →
      p.val ∣ f n ∧ ¬ p.val ^ 2 ∣ f n := by
    simpa only [hits, dif_pos hp] using (localClasses p hp).choose_spec
  apply WeightedPrimeSieve.zero_density _ hits k
  · intro δ pos
    obtain ⟨B, good, big⟩ := mass (-4 * Real.log δ)
    refine ⟨B, fun p h => (spec p (good p h)).1.ge,
      (PrimeProductDecay.weighted_product_le_exp B).trans_lt ?_⟩
    rw [← Real.exp_log pos]
    apply Real.exp_lt_exp.mpr
    linarith
  · rintro n ⟨P, size, away⟩
    refine ⟨P, size, fun p hit => ?_⟩
    by_cases hp : p ∈ primes
    · obtain ⟨divides, low⟩ := (spec p hp).2 n hit
      have nz : f n ≠ 0 := fun h => low (h ▸ dvd_zero _)
      by_contra absent
      exact low (away _ (Nat.mem_primeFactors.mpr ⟨p.property, divides, nz⟩) absent)
    · simp [hits, hp] at hit

/-- A polynomial has arbitrarily many distinct prime factors of multiplicity
one at almost every input, uniformly in the starting point, provided its
simple-root primes have divergent reciprocal sum. -/
theorem polynomial_zero_density_of_simple_primes (F : ℤ[X]) (k : ℕ)
    (primes : Set Nat.Primes)
    (mass : ∀ C : ℝ, ∃ B : Finset Nat.Primes,
      (∀ p ∈ B, p ∈ primes) ∧ C < ∑ p ∈ B, (1 : ℝ) / p)
    (roots : ∀ p ∈ primes, ∃ a : ℕ, a < p.val ∧
      (p.val : ℤ) ∣ F.eval (a : ℤ) ∧ ¬ (p.val : ℤ) ∣ F.derivative.eval (a : ℤ)) :
    UniformBlockDensity.ZeroDensity (fewSimpleValues (fun n => (F.eval (n : ℤ)).natAbs) k) := by
  apply few_simple_values_zero_density _ k primes mass
  intro p hp
  obtain ⟨a, lt, root, simple⟩ := roots p hp
  exact PolynomialSieve.simple_root_forbidden_classes p.property lt F root simple

/-- Every integer simple root supplies enough simple-root primes.
The polynomial may have other roots of any multiplicity. -/
theorem polynomial_zero_density_of_integer_root (F : ℤ[X]) (r : ℤ)
    (root : F.eval r = 0) (simple : F.derivative.eval r ≠ 0) (k : ℕ) :
    UniformBlockDensity.ZeroDensity (fewSimpleValues (fun n => (F.eval (n : ℤ)).natAbs) k) := by
  let D := (F.derivative.eval r).natAbs + 2
  have large : 2 ≤ D := by dsimp [D]; omega
  apply polynomial_zero_density_of_simple_primes F k {p | p.val % D = 1}
    (PrimeProductDecay.exists_one_mod_mass D large)
  intro p hp
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  change p.val % D = 1 at hp
  have smaller : (F.derivative.eval r).natAbs < p.val := by
    by_contra! h
    have lt : p.val < D := by dsimp [D]; omega
    rw [Nat.mod_eq_of_lt lt] at hp
    exact p.property.ne_one hp
  let a := (r : ZMod p.val).val
  have reduced : (a : ZMod p.val) = (r : ZMod p.val) := ZMod.natCast_zmod_val _
  have eq : (p.val : ℤ) ∣ (a : ℤ) - r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using sub_eq_zero.mpr reduced
  have eval (G : ℤ[X]) : (p.val : ℤ) ∣ G.eval (a : ℤ) - G.eval r :=
    eq.trans (Polynomial.sub_dvd_eval_sub _ _ G)
  refine ⟨a, ZMod.val_lt _, ?_, ?_⟩
  · simpa [root] using eval F
  · intro h
    have div := (dvd_sub_right h).mp (eval F.derivative)
    have size := Nat.le_of_dvd (Int.natAbs_pos.mpr simple) (Int.natCast_dvd.mp div)
    omega

end CubeCheck.Density

#print axioms CubeCheck.Density.polynomial_zero_density_of_simple_primes
#print axioms CubeCheck.Density.polynomial_zero_density_of_integer_root
