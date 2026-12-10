import Research.QuadraticSimplePrimeDensity
import Research.UniformDensityNeighbors

/-! A fixed finite set of common prime divisors is enough to preserve the
density conclusion when multiplying a polynomial by another factor. -/

open Finset Polynomial
namespace CubeCheck.Density

/-- Boundedly many first-power divisors of a product bound those of any
factor, up to the common prime divisors. This includes zero values. -/
theorem few_simple_values_mul_subset (f g : ℕ → ℕ) (E : Finset ℕ)
    (common : ∀ n q, q.Prime → q ∣ f n → q ∣ g n → q ∈ E) (k : ℕ) :
    fewSimpleValues (fun n => f n * g n) k ⊆ fewSimpleValues f (k + E.card) := by
  rintro n ⟨P, size, away⟩
  refine ⟨P ∪ E, (card_union_le _ _).trans (Nat.add_le_add_right size _), ?_⟩
  intro q hq absent
  obtain ⟨prime, first, nonzero⟩ := Nat.mem_primeFactors.mp hq
  have good : ¬q ∣ g n := fun h => absent (mem_union_right _ (common n q prime first h))
  have gn : g n ≠ 0 := fun h => good (h ▸ dvd_zero _)
  have mem : q ∈ (f n * g n).primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime, dvd_mul_of_dvd_left first _, mul_ne_zero nonzero gn⟩
  have high := away q mem (fun h => absent (mem_union_left _ h))
  exact ((prime.coprime_iff_not_dvd.mpr good).pow_left 2).dvd_of_dvd_mul_right high

/-- A Bézout identity with a nonzero integer on the right bounds all shared
prime divisors by the prime divisors of that integer. -/
theorem polynomial_product_zero_density (F G S T : ℤ[X]) (c : ℤ) (hc : c ≠ 0)
    (bezout : S * F + T * G = C c)
    (base : ∀ k, UniformBlockDensity.ZeroDensity (fewSimpleValues
      (fun n => (F.eval (n:ℤ)).natAbs) k)) (k : ℕ) :
    UniformBlockDensity.ZeroDensity (fewSimpleValues (fun n => ((F*G).eval (n:ℤ)).natAbs) k) := by
  have common (n q : ℕ) (prime : q.Prime) (df : q ∣ (F.eval (n:ℤ)).natAbs)
      (dg : q ∣ (G.eval (n:ℤ)).natAbs) : q ∈ c.natAbs.primeFactors := by
    have eq := congrArg (Polynomial.eval (n:ℤ)) bezout
    simp only [eval_add,eval_mul,eval_C] at eq
    have div : (q:ℤ) ∣ c := eq ▸ dvd_add
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr df) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr dg) _)
    exact Nat.mem_primeFactors.mpr ⟨prime,Int.natCast_dvd.mp div,Int.natAbs_ne_zero.mpr hc⟩
  have sub := few_simple_values_mul_subset _ _ c.natAbs.primeFactors common k
  intro ε pos
  obtain ⟨N, bound⟩ := base (k+c.natAbs.primeFactors.card) ε pos
  refine ⟨N,fun b m long => ?_⟩
  simp only [eval_mul,Int.natAbs_mul]
  exact (Nat.cast_le.mpr (UniformBlockDensity.count_mono_set sub b m)).trans (bound b m long)

end CubeCheck.Density
#print axioms CubeCheck.Density.polynomial_product_zero_density
