import Research.CyclotomicRootPrimeDensity
import Research.PolynomialCoprimeDenominators
import Mathlib.FieldTheory.Perfect

/-! A separable cyclotomic witness and any rationally coprime cofactor
preserve divergence of the reciprocal sum of simple-root primes. -/

open Polynomial Finset

namespace CubeCheck.Density

/-- A squarefree polynomial over the rationals needs only the cyclotomic
witness; its Bézout constant exists by clearing denominators. -/
theorem cyclotomic_witness_prime_mass_of_squarefree (F T : ℤ[X]) {m : ℕ} (hm : 0 < m)
    (witness : cyclotomic m ℤ ∣ F.comp T) (sq : Squarefree (F.map (algebraMap ℤ ℚ)))
    (bound : ℝ) : ∃ B : Finset Nat.Primes, (∀ p ∈ B, p ∈ simpleRootPrimes F) ∧
      bound < ∑ p ∈ B, (1 : ℝ)/p := by
  have cop : IsCoprime (F.map (algebraMap ℤ ℚ)) (F.derivative.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map]
    exact PerfectField.separable_iff_squarefree.mpr sq
  obtain ⟨S,U,c,hc,bez⟩ := integer_polynomial_bezout_of_coprime F F.derivative cop
  exact cyclotomic_witness_prime_mass F T S U hm witness c hc bez bound

private theorem mass_remove_bounded (P : Set Nat.Primes)
    (h : ∀ C : ℝ, ∃ B : Finset Nat.Primes, (∀ p ∈ B, p ∈ P) ∧ C < ∑ p ∈ B, (1:ℝ)/p)
    (M : ℕ) (C : ℝ) : ∃ B : Finset Nat.Primes, (∀ p ∈ B, p ∈ P ∧ M < p.val) ∧
      C < ∑ p ∈ B, (1:ℝ)/p := by
  classical
  have fin : Set.Finite {p : Nat.Primes | p.val ≤ M} :=
    (Set.finite_le_nat M).preimage Subtype.val_injective.injOn
  let E := fin.toFinset
  let w (p : Nat.Primes) : ℝ := 1/p
  obtain ⟨B,good,large⟩ := h (C + ∑ p ∈ E, w p)
  refine ⟨B.filter (· ∉ E), ?_, ?_⟩
  · intro p hp
    obtain ⟨inB,out⟩ := mem_filter.mp hp
    exact ⟨good p inB, lt_of_not_ge (fun le => out (fin.mem_toFinset.mpr le))⟩
  · have split := sum_filter_add_sum_filter_not B (· ∈ E) w
    have le : ∑ p ∈ B.filter (· ∈ E), w p ≤ ∑ p ∈ E, w p :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        (fun p _ _ => by dsimp [w]; positivity)
    change C < ∑ p ∈ B.filter (· ∉ E), w p
    change C + ∑ p ∈ E, w p < ∑ p ∈ B, w p at large
    linarith

/-- A coprime cofactor preserves the divergent simple-root prime sum, even
if that cofactor itself has repeated irreducible factors. -/
theorem simple_root_prime_mass_mul_of_coprime (F G : ℤ[X])
    (cop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)))
    (base : ∀ C : ℝ, ∃ B : Finset Nat.Primes, (∀ p ∈ B, p ∈ simpleRootPrimes F) ∧
      C < ∑ p ∈ B, (1 : ℝ)/p) (bound : ℝ) :
    ∃ B : Finset Nat.Primes, (∀ p ∈ B, p ∈ simpleRootPrimes (F*G)) ∧
      bound < ∑ p ∈ B, (1 : ℝ)/p := by
  obtain ⟨S,U,c,hc,bez⟩ := integer_polynomial_bezout_of_coprime F G cop
  obtain ⟨B,good,big⟩ := mass_remove_bounded (simpleRootPrimes F) base c.natAbs bound
  refine ⟨B,?_,big⟩
  intro p hp
  obtain ⟨⟨a,lt,root,nonsing⟩,tall⟩ := good p hp
  have ng : ¬ (p.val:ℤ) ∣ G.eval (a:ℤ) := by
    intro gr
    have eq := congrArg (Polynomial.eval (a:ℤ)) bez
    simp only [eval_add,eval_mul,eval_C] at eq
    have div : (p.val:ℤ) ∣ c := eq ▸ dvd_add (dvd_mul_of_dvd_right root _)
      (dvd_mul_of_dvd_right gr _)
    exact (not_le_of_gt tall) (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp div))
  refine ⟨a,lt,by rw [eval_mul]; exact dvd_mul_of_dvd_left root _, ?_⟩
  intro d
  rw [derivative_mul,eval_add,eval_mul,eval_mul] at d
  have first := (dvd_add_left (dvd_mul_of_dvd_left root _)).mp d
  have qp : Prime (p.val:ℤ) := Nat.prime_iff_prime_int.mp p.property
  exact (qp.dvd_or_dvd first).elim nonsing ng

end CubeCheck.Density

#print axioms CubeCheck.Density.cyclotomic_witness_prime_mass_of_squarefree
#print axioms CubeCheck.Density.simple_root_prime_mass_mul_of_coprime
