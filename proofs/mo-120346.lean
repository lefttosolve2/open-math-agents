import OMAStatements.S_mo_120346

-- Problem: Moments of random matrices - when are they finite
-- Upstream: formal-conjectures statements/mo-120346.lean:0 (declaration OMA.S_mo_120346.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Every entry is integrable because it is a polynomial in the Gaussian entries of `Y`, their
conjugates and constants, and Gaussian variables have moments of every order. Precisely, call a
complex random variable good if it lies in `L^n` for every natural `n`. Constants and the entries
of `Y` are good (`HasGaussianLaw.memLp`); good variables are closed under addition, conjugation
and multiplication (Hölder with `1/(2n) + 1/(2n) = 1/n`), hence under finite sums. By induction on
the power, every entry of `(A (μ + Y)(μ + Y)ᴴ)^n` is good, and `L^1` means integrable.
Neither the Hermitian condition, the centering, `N < K` nor independence is needed.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace OMA.MO120346Proof

lemma holder (n : ℕ) : ENNReal.HolderTriple ((2 * n : ℕ) : ℝ≥0∞) ((2 * n : ℕ) : ℝ≥0∞) n := by
  constructor
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · push_cast
    rw [← two_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Moments of every natural order. -/
def Good (P : Measure Ω) (f : Ω → ℂ) : Prop := ∀ n : ℕ, MemLp f n P

lemma good_const [IsFiniteMeasure P] (c : ℂ) : Good P (fun _ => c) := fun _ => memLp_const c

lemma good_add {f g : Ω → ℂ} (hf : Good P f) (hg : Good P g) : Good P (fun ω => f ω + g ω) :=
  fun n => (hf n).add (hg n)

lemma good_mul {f g : Ω → ℂ} (hf : Good P f) (hg : Good P g) : Good P (fun ω => f ω * g ω) := by
  intro n
  have := holder n
  exact MemLp.mul' (hg (2 * n)) (hf (2 * n))

lemma good_star {f : Ω → ℂ} (hf : Good P f) : Good P (fun ω => star (f ω)) :=
  fun n => (hf n).star

lemma good_sum [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, Good P (f i)) : Good P (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const (P := P) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact good_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end OMA.MO120346Proof

open OMA.MO120346Proof in
theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hY _ _ n i j
  -- entries of `μ + Y`
  have hE : ∀ a b, Good P (fun ω => (μ + Y ω) a b) := by
    intro a b
    have hYg : Good P (fun ω => Y ω a b) := fun m =>
      (hY a b).memLp (ENNReal.natCast_ne_top m)
    simpa [Matrix.add_apply] using good_add (good_const (P := P) (μ a b)) hYg
  -- entries of `(μ + Y)(μ + Y)ᴴ`
  have hM : ∀ a b, Good P (fun ω => ((μ + Y ω) * (μ + Y ω)ᴴ) a b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact good_sum _ fun k _ => good_mul (hE a k) (good_star (hE b k))
  -- entries of `A (μ + Y)(μ + Y)ᴴ`
  have hB : ∀ a b, Good P (fun ω => (A * ((μ + Y ω) * (μ + Y ω)ᴴ)) a b) := by
    intro a b
    simp only [Matrix.mul_apply]
    refine good_sum _ fun k _ => good_mul (good_const _) ?_
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hM k b
  -- powers
  have hpow : ∀ (m : ℕ) (a b : Fin N),
      Good P (fun ω => ((A * ((μ + Y ω) * (μ + Y ω)ᴴ) : Matrix (Fin N) (Fin N) ℂ) ^ m) a b) := by
    intro m
    induction m with
    | zero =>
      intro a b
      simp only [pow_zero]
      exact good_const _
    | succ m ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply]
      exact good_sum _ fun k _ => good_mul (ih a k) (hB k b)
  exact memLp_one_iff_integrable.1 (by simpa using hpow n i j 1)
