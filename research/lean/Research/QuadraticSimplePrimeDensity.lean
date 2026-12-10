import Research.PolynomialSimplePrimeDensity
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Quadratic reciprocity supplies a progression of simple-root primes for
every quadratic with nonzero discriminant, including irreducible quadratics. -/

open Finset Polynomial
namespace CubeCheck.Density

private theorem quadratic_field_root {K : Type*} [Field K] (A B C t : K)
    (ha : A ≠ 0) (htwo : (2 : K) ≠ 0) (ht : t ≠ 0) (sq : t * t = B ^ 2 - 4 * A * C) :
    ∃ x : K, A * x ^ 2 + B * x + C = 0 ∧ 2 * A * x + B ≠ 0 := by
  let x := (t - B) / (2 * A)
  have e : (2 * A) * x = t - B := by
    dsimp [x]
    exact mul_div_cancel₀ _ (mul_ne_zero htwo ha)
  refine ⟨x, ?_, ?_⟩
  · apply mul_left_cancel₀ (show (4 : K) * A ≠ 0 by
      have four : (4 : K) = 2 * 2 := by norm_num
      rw [four]; exact mul_ne_zero (mul_ne_zero htwo htwo) ha)
    linear_combination (2 * A * x + B + t) * e + sq
  · have d : 2 * A * x + B = t := by linear_combination e
    rwa [d]

/-- Fix a quadratic with integer coefficients and nonzero discriminant. For
each k, the inputs whose polynomial value has at most k distinct prime factors
of multiplicity one have uniform upper density zero. -/
theorem quadratic_zero_density (A B C₀ : ℤ) (ha : A ≠ 0)
    (hd : B^2 - 4*A*C₀ ≠ 0) (k : ℕ) :
    UniformBlockDensity.ZeroDensity (fewSimpleValues
      (fun n => (A*(n:ℤ)^2+B*n+C₀).natAbs) k) := by
  let F : ℤ[X] := C A * X^2 + C B * X + C C₀
  let Δ := B^2 - 4*A*C₀
  let D := (4*Δ.natAbs)*(A.natAbs+1)
  have dp : 0 < Δ.natAbs := Int.natAbs_pos.mpr hd
  have bounds : 2 ≤ D ∧ A.natAbs < D ∧ Δ.natAbs < D := by
    dsimp only [D]
    constructor
    · nlinarith [Nat.zero_le A.natAbs, Nat.mul_le_mul_left A.natAbs dp]
    constructor <;> nlinarith [Nat.zero_le A.natAbs, Nat.mul_le_mul_left A.natAbs dp]
  suffices h : UniformBlockDensity.ZeroDensity (fewSimpleValues (fun n => (F.eval (n:ℤ)).natAbs) k) by
    simpa [F] using h
  apply polynomial_zero_density_of_simple_primes F k {p | p.val % D = 1}
    (PrimeProductDecay.exists_one_mod_mass D bounds.1)
  intro p hp
  change p.val % D = 1 at hp
  let : Fact p.val.Prime := ⟨p.property⟩
  have big : D ≤ p.val := by
    by_contra! lt
    exact p.property.ne_one (Nat.mod_eq_of_lt lt ▸ hp)
  have pgt : 2 < p.val := by dsimp only [D] at big; nlinarith [Nat.zero_le A.natAbs, Nat.mul_le_mul_left A.natAbs dp]
  have oddp := p.property.odd_of_ne_two (by omega)
  have modD : p.val % (4*Δ.natAbs) = 1 := by
    rw [← Nat.mod_mod_of_dvd p.val (show 4*Δ.natAbs ∣ D from dvd_mul_right _ _), hp,
      Nat.mod_eq_of_lt (by omega)]
  have js : jacobiSym Δ p.val = 1 := by
    rw [jacobiSym.mod_right Δ oddp, modD, jacobiSym.one_right]
  obtain ⟨t, tsq⟩ := ZMod.isSquare_of_jacobiSym_eq_one js
  have smallCast (z : ℤ) (nz : z ≠ 0) (small : z.natAbs < p.val) : (z : ZMod p.val) ≠ 0 := by
    intro e
    have div := (ZMod.intCast_zmod_eq_zero_iff_dvd z p.val).mp e
    exact (Nat.not_le_of_lt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp div))
  have del := smallCast Δ hd (bounds.2.2.trans_le big)
  have tne : t ≠ 0 := by intro e; rw [tsq,e,mul_zero] at del; exact del rfl
  have p2 : (2 : ZMod p.val) ≠ 0 := by
    simpa using smallCast 2 (by decide) (by simpa using pgt)
  have s : t * t = (B : ZMod p.val)^2 - 4*(A : ZMod p.val)*C₀ := by
    simpa [Δ] using tsq.symm
  obtain ⟨x, root, der⟩ := quadratic_field_root (A : ZMod p.val) B C₀ t
    (smallCast A ha (bounds.2.1.trans_le big)) p2 tne s
  refine ⟨x.val, ZMod.val_lt x, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [F] using root
  · intro e
    apply der
    simpa [F, mul_comm, mul_left_comm, mul_assoc] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e

/-- At discriminant zero every simple prime is confined to the divisors of 4A.
Thus a fixed finite exceptional set covers every input. -/
theorem repeated_quadratic_all_inputs (A B C₀ : ℤ) (ha : A ≠ 0)
    (hd : B^2 - 4*A*C₀ = 0) :
    fewSimpleValues (fun n => (A*(n:ℤ)^2+B*n+C₀).natAbs)
      (4*A.natAbs).primeFactors.card = Set.univ := by
  ext n
  constructor
  · exact fun _ => Set.mem_univ _
  · intro _
    let value := A*(n:ℤ)^2+B*n+C₀
    let x := 2*A*(n:ℤ)+B
    have identity : 4*A*value = x^2 := by
      dsimp only [value,x]
      linear_combination -hd
    have absId : (4*A.natAbs)*value.natAbs = x.natAbs^2 := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs identity
    refine ⟨(4*A.natAbs).primeFactors, le_rfl, ?_⟩
    intro q hq absent
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hq
    have cop := prime.coprime_iff_not_dvd.mpr (fun h => absent
      (Nat.mem_primeFactors.mpr ⟨prime,h,mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr ha)⟩))
    have dx : q ∣ x.natAbs := prime.dvd_of_dvd_pow (absId ▸ dvd_mul_of_dvd_right divides (4*A.natAbs))
    exact (cop.pow_left 2).dvd_of_dvd_mul_left (absId.symm ▸ pow_dvd_pow_of_dvd dx 2)

/-- The discriminant exactly characterizes when the count of distinct
multiplicity-one prime factors of a genuine quadratic tends to infinity
outside sets of uniform upper density zero. -/
theorem quadratic_zero_density_iff (A B C₀ : ℤ) (ha : A ≠ 0) :
    (∀ k, UniformBlockDensity.ZeroDensity (fewSimpleValues
      (fun n => (A*(n:ℤ)^2+B*n+C₀).natAbs) k)) ↔ B^2-4*A*C₀ ≠ 0 := by
  refine ⟨?_, fun hd k => quadratic_zero_density A B C₀ ha hd k⟩
  intro all hd
  have h := all (4*A.natAbs).primeFactors.card
  rw [repeated_quadratic_all_inputs A B C₀ ha hd] at h
  obtain ⟨N, bound⟩ := h (1/2) (by norm_num)
  have bad := bound 0 (N+1) (by omega)
  simp [UniformBlockDensity.count] at bad
  linarith [Nat.cast_nonneg (α := ℝ) N]

end CubeCheck.Density
#print axioms CubeCheck.Density.quadratic_zero_density
#print axioms CubeCheck.Density.quadratic_zero_density_iff
