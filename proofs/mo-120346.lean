import OMAStatements.S_mo_120346
import Mathlib

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

private def Good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ) : Prop :=
  ∀ p : ℝ≥0, 0 < p → MemLp f (p : ℝ≥0∞) P

private lemma good_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : Good P f) (hg : Good P g) : Good P (fun w => f w * g w) := by
  intro p hp
  have h : 0 < 2 * p := by positivity
  have : ENNReal.HolderTriple ((2*p : ℝ≥0) : ℝ≥0∞) ((2*p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) :=
    (ENNReal.holderTriple_coe_iff hp.ne').2 ⟨by field_simp <;> norm_num, h, h⟩
  exact (hg _ h).mul (hf _ h)

private lemma good_matmul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b c : ℕ}
    {F : Ω → Matrix (Fin a) (Fin b) ℂ} {G : Ω → Matrix (Fin b) (Fin c) ℂ}
    (hF : ∀ i j, Good P (fun w => F w i j)) (hG : ∀ i j, Good P (fun w => G w i j))
    (i j) : Good P (fun w => (F w * G w) i j) := by
  intro p hp
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum Finset.univ (fun k _ => good_mul (hF i k) (hG k j) p hp)

theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hY _ _ n i j
  let Z := fun w => μ + Y w
  let B := fun w => A * (Z w * (Z w)ᴴ)
  have hZ (i j) : Good P (fun w => Z w i j) := by
    intro p hp
    exact (memLp_const (μ i j)).add ((hY i j).memLp (by simp))
  have hS (i j) : Good P (fun w => (Z w)ᴴ i j) := by
    intro p hp
    exact (hZ j i p hp).star
  have hB (i j) : Good P (fun w => B w i j) :=
    good_matmul (F := fun _ => A) (fun a b _ _ => memLp_const (A a b)) (good_matmul hZ hS) i j
  have hpow (m : ℕ) : ∀ a b, Good P (fun w => (B w ^ m) a b) := by
    induction m with
    | zero => intro a b p hp; simp only [pow_zero]; exact memLp_const _
    | succ m ih =>
      intro a b
      simp only [pow_succ]
      exact good_matmul ih hB a b
  exact memLp_one_iff_integrable.mp (hpow n i j 1 zero_lt_one)
