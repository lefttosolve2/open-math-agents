import OMAStatements.S_mo_430055
import Mathlib

/-!
Disproof of MathOverflow 430055 as stated: a positive right spectral gap need not pass to the
product of two independent copies of the chain.

Take `S = Bool` with the uniform law `π`, and let `P` be the deterministic flip `b ↦ !b`. It
leaves `π` invariant. A mean-zero `f` satisfies `f false = -f true`, so
`⟨f, P f⟩ = -(f true)² ≤ 0 · ‖f‖²`. Hence `P` has right gap `c = 0`. The product chain
`P' (x, y) = δ_{!x} ⊗ δ_{!y}` fixes `f (x, y) = u x · u y` with `u = (1, -1)`. This `f` has
mean zero under `π ⊗ π` and `⟨f, P' f⟩ = ‖f‖² = 1`, so no `c < 1` works for `P'`.
-/

open OMA.S_mo_430055
open MeasureTheory ProbabilityTheory

namespace OMA.P430055

/-- The uniform law on `Bool`. -/
noncomputable def π : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure π := by
  constructor
  simp only [π, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma integral_π (g : Bool → ℝ) : ∫ x, g x ∂π = (g true + g false) / 2 := by
  rw [π, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

/-- The flip kernel. -/
noncomputable def P : Kernel Bool Bool :=
  Kernel.deterministic (fun b : Bool => !b) (measurable_of_finite _)

/-- The product of two independent flips. -/
noncomputable def P' : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic (fun z : Bool × Bool => (!z.1, !z.2)) (measurable_of_finite _)

instance : IsMarkovKernel P := by unfold P; infer_instance

lemma P_apply (b : Bool) : P b = Measure.dirac (!b) := Kernel.deterministic_apply _ _

lemma P'_apply (z : Bool × Bool) : P' z = Measure.dirac (!z.1, !z.2) :=
  Kernel.deterministic_apply _ _

lemma hP' : ∀ x y, P' (x, y) = (P x).prod (P y) := by
  intro x y
  rw [P'_apply, P_apply, P_apply, Measure.dirac_prod_dirac]

lemma invariant : P.Invariant π := by
  unfold Kernel.Invariant
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [π, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, P_apply,
    Measure.smul_apply, Measure.add_apply, smul_eq_mul, Bool.not_true, Bool.not_false]
  rw [add_comm]

lemma gapP : PosRightGap π P := by
  refine ⟨0, by norm_num, fun f _ hf0 => ?_⟩
  have hinner : ∀ x, ∫ y, f y ∂(P x) = f (!x) := fun x => by rw [P_apply, integral_dirac]
  simp_rw [hinner]
  rw [integral_π, zero_mul]
  rw [integral_π] at hf0
  simp only [Bool.not_true, Bool.not_false]
  have h : f false = -f true := by linarith
  rw [h]
  nlinarith [sq_nonneg (f true)]

/-- `u = (1, -1)`. -/
def u (b : Bool) : ℝ := if b then 1 else -1

lemma u_not (b : Bool) : u (!b) = -u b := by cases b <;> simp [u]

lemma u_sq (b : Bool) : u b * u b = 1 := by cases b <;> simp [u]

end OMA.P430055

open OMA.P430055 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro h
  obtain ⟨c, hc, hcf⟩ := h Bool π P P' invariant hP' gapP
  set f : Bool × Bool → ℝ := fun z => u z.1 * u z.2 with hf
  have hfsq : ∀ z, f z * f z = 1 := fun z => by
    simp only [hf]
    calc u z.1 * u z.2 * (u z.1 * u z.2) = (u z.1 * u z.1) * (u z.2 * u z.2) := by ring
      _ = 1 := by rw [u_sq, u_sq, one_mul]
  have hf2 : MemLp f 2 (π.prod π) :=
    MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        have h1 := hfsq z
        have h2 : |f z| * |f z| = 1 := by rw [← abs_mul, h1, abs_one]
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (f z)])
  have hf0 : ∫ z, f z ∂(π.prod π) = 0 := by
    rw [hf, integral_prod_mul (fun x => u x) (fun y => u y), integral_π]
    simp [u]
  have hinner : ∀ z, ∫ w, f w ∂(P' z) = f z := fun z => by
    rw [P'_apply, integral_dirac]
    simp only [hf, u_not]
    ring
  have key := hcf f hf2 hf0
  simp_rw [hinner] at key
  have h1 : ∫ z, f z * f z ∂(π.prod π) = 1 := by
    simp_rw [hfsq]; simp
  have h2 : ∫ z, f z ^ 2 ∂(π.prod π) = 1 := by
    simp_rw [sq, hfsq]; simp
  rw [h1, h2, mul_one] at key
  linarith
