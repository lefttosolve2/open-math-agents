import OMAStatements.S_mo_475415
import Mathlib.LinearAlgebra.Matrix.Integer

-- Reduction mo-475415.R1 of Can P-recursive functions assume only prime values?
-- Credit: @para1lel
-- Real coefficients can be replaced by integral coefficients without changing the sequence
-- or the recurrence order. Order zero forces finite support. The remaining cases are split
-- into a two-term polynomial relation and recurrences of order at least two.

namespace OMA.R_mo_475415_R1

open Polynomial

/-- Change the coefficient field to the integers while preserving the recurrence order. -/
theorem integral_recurrence (f : ℕ → ℤ) (d : ℕ) (P : Fin (d + 1) → ℝ[X])
    (hlast : P (Fin.last d) ≠ 0)
    (h : ∀ n : ℕ, ∑ i : Fin (d + 1), (P i).eval (n : ℝ) * (f (n + i) : ℝ) = 0) :
    ∃ Q : Fin (d + 1) → ℤ[X], Q (Fin.last d) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (d + 1), (Q i).eval (n : ℤ) * f (n + i) = 0 := by
  classical
  let basis := Module.Basis.ofVectorSpace ℚ ℝ
  let k := (P (Fin.last d)).natDegree
  have hc : (P (Fin.last d)).coeff k ≠ 0 := by
    exact leadingCoeff_ne_zero.mpr hlast
  obtain ⟨j, hj⟩ : ∃ j, basis.coord j ((P (Fin.last d)).coeff k) ≠ 0 := by
    by_contra! hz
    exact hc (basis.forall_coord_eq_zero_iff.mp hz)
  let π := basis.coord j
  let N := (Finset.univ.sup fun i => (P i).natDegree) + 1
  have hN (i : Fin (d + 1)) : (P i).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i))
  let A : Matrix (Fin (d + 1)) (Fin N) ℚ := fun i t => π ((P i).coeff t)
  have hden : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
  have hA (i : Fin (d + 1)) (t : Fin N) : (A.num i t : ℚ) = (A.den : ℚ) * A i t := by
    rw [mul_comm]
    exact (div_eq_iff hden).mp (A.num_div_den i t)
  let Q (i : Fin (d + 1)) : ℤ[X] := ∑ t : Fin N, monomial (t : ℕ) (A.num i t)
  refine ⟨Q, ?_, ?_⟩
  · have hQ : (Q (Fin.last d)).coeff k = A.num (Fin.last d) ⟨k, hN _⟩ := by
      simp only [Q, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single (⟨k, hN _⟩ : Fin N)]
      · simp
      · intro t _ ht
        exact if_neg (fun he => ht (Fin.ext he))
      · simp
    intro hzero
    rw [hzero, coeff_zero] at hQ
    have hn : (A.num (Fin.last d) ⟨k, hN _⟩ : ℚ) ≠ 0 := by
      rw [hA]
      exact mul_ne_zero hden hj
    exact hn (by rw [← hQ, Int.cast_zero])
  · have commute (i : Fin (d + 1)) (n : ℕ) :
        (↑((Q i).eval (n : ℤ)) : ℚ) = (A.den : ℚ) * π ((P i).eval (n : ℝ)) := by
      simp only [Q, eval_finsetSum, eval_monomial, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, hA, eval_eq_sum_range' (hN i), map_sum, ← Fin.sum_univ_eq_sum_range,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have hπ : π ((P i).coeff t * (n : ℝ) ^ (t : ℕ)) =
          π ((P i).coeff t) * (n : ℚ) ^ (t : ℕ) := by
        rw [mul_comm ((P i).coeff t), mul_comm (π ((P i).coeff t))]
        simpa only [Rat.smul_def, Rat.cast_id, Rat.cast_pow, Rat.cast_natCast]
          using π.map_smul ((n : ℚ) ^ (t : ℕ)) ((P i).coeff t)
      rw [hπ]
      exact mul_assoc _ _ _
    intro n
    have hπ : ∀ i : Fin (d + 1), π ((P i).eval (n : ℝ) * (f (n + i) : ℝ)) =
        π ((P i).eval (n : ℝ)) * (f (n + i) : ℚ) := by
      intro i
      rw [mul_comm ((P i).eval (n : ℝ)), mul_comm (π ((P i).eval (n : ℝ)))]
      simpa only [Rat.smul_def, Rat.cast_id, Rat.cast_intCast]
        using π.map_smul (f (n + i) : ℚ) ((P i).eval (n : ℝ))
    have hz := congrArg π (h n)
    rw [map_sum, map_zero] at hz
    apply (Int.cast_injective (α := ℚ))
    simp only [Int.cast_zero, Int.cast_sum, Int.cast_mul, commute, mul_assoc, ← hπ,
      ← Finset.mul_sum, hz, mul_zero]

/-- The first-order case, expressed as a two-term integral relation. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℤ) (a b : ℤ[X]), b ≠ 0 →
    (∀ n : ℕ, a.eval (n : ℤ) * f n + b.eval (n : ℤ) * f (n + 1) = 0) →
    (∀ B : ℕ, ∃ n, B < (f n).natAbs) →
    {n : ℕ | 1 < (f n).natAbs ∧ ¬ (f n).natAbs.Prime}.Infinite

/-- The higher-order case for sequences whose multiples of each fixed prime
are bounded in magnitude. An unbounded set of such multiples already gives infinitely many
composites. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℤ) (d : ℕ) (Q : Fin (d + 2 + 1) → ℤ[X]), Q (Fin.last (d + 2)) ≠ 0 →
    (∀ n : ℕ, ∑ i : Fin (d + 2 + 1), (Q i).eval (n : ℤ) * f (n + i) = 0) →
    (∀ B : ℕ, ∃ n, B < (f n).natAbs) →
    (∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ n, p ∣ (f n).natAbs → (f n).natAbs ≤ B) →
    {n : ℕ | 1 < (f n).natAbs ∧ ¬ (f n).natAbs.Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_475415.main := by
  classical
  intro hfirst hhigher f d P hP hrec hu
  obtain ⟨Q, hQ, hQrec⟩ := integral_recurrence f d P hP hrec
  cases d with
  | zero =>
    have hroots := finite_setOfPred_isRoot hQ
    have hsupport : {n : ℕ | f n ≠ 0}.Finite := by
      apply (hroots.preimage (Nat.cast_injective (R := ℤ)).injOn).subset
      intro n hn
      have hz : (Q 0).eval (n : ℤ) * f n = 0 := by
        simpa using hQrec n
      exact (mul_eq_zero.mp hz).resolve_right hn
    obtain ⟨B, hB⟩ := Set.exists_upper_bound_image _ (fun n => (f n).natAbs) hsupport
    obtain ⟨n, hn⟩ := hu (f B).natAbs
    exfalso
    apply hn.not_ge
    apply hB n
    change f n ≠ 0
    intro hz
    simp [hz] at hn
  | succ d =>
    cases d with
    | zero =>
      exact hfirst f (Q 0) (Q 1) hQ (fun n => by simpa [Fin.sum_univ_two] using hQrec n) hu
    | succ d =>
      by_contra hfinite
      obtain ⟨B, hB⟩ := Set.exists_upper_bound_image _ (fun n => (f n).natAbs)
        (Classical.not_not.mp hfinite)
      apply hfinite
      apply hhigher f d Q hQ hQrec hu
      intro p hp
      refine ⟨max (f B).natAbs p, fun n hd => ?_⟩
      by_contra! hlarge
      have hgt := (le_max_right (f B).natAbs p).trans_lt hlarge
      have hn : n ∈ {n : ℕ | 1 < (f n).natAbs ∧ ¬ (f n).natAbs.Prime} :=
        ⟨hp.one_lt.trans hgt, fun hprime => by
          rcases (Nat.dvd_prime hprime).mp hd with he | he
          · exact hp.ne_one he
          · exact hgt.ne he⟩
      exact hlarge.not_ge ((hB n hn).trans (le_max_left (f B).natAbs p))

end OMA.R_mo_475415_R1
