import Mathlib

/-! Source: https://mathoverflow.net/questions/258767 -/

namespace OMA.S_mo_258767

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Disk (E : Type) [NormedAddCommGroup E] (r : ℝ) :=
  Metric.closedBall (0 : E) r

noncomputable def orderAtZero {n : ℕ} (g : MvPolynomial (Fin n) ℂ) : ℕ :=
  sInf {k | ∃ m ∈ g.support, Finsupp.degree m = k}

noncomputable def circle (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)


def point {n : ℕ} {r : ℝ} {v : Space n} (hv : ‖v‖ = 1) (z : Disk ℂ r) :
    Disk (Space n) r :=
  ⟨z.val • v, by simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, hv, mul_one]
    using z.property⟩

noncomputable def onBoundary {r : ℝ} (hr : 0 < r) (t : ℝ) : Disk ℂ r :=
  ⟨(r : ℂ) * circle t, by
    have hn : ‖circle t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp [Metric.mem_closedBall, dist_zero_right, hn, abs_of_pos hr]⟩

noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- A norm-preserving representative on a ball, with the complex line
parametrized by a unit vector. The degree of the normalized boundary map
is the endpoint displacement of a continuous real lift in turns. -/
theorem main : ∀ (n : ℕ) (r : ℝ) (hr : 0 < r) (v : Space n) (hv : ‖v‖ = 1)
    (F : Disk (Space n) r ≃ₜ Disk (Space n) r)
    (g : MvPolynomial (Fin n) ℂ),
    (∀ z, ‖(F z).val‖ = ‖z.val‖) →
    g.coeff 0 = 0 →
    (∀ z : Disk ℂ r,
        MvPolynomial.eval (fun i => (point hv z).val i) g = 0 ∨
        MvPolynomial.eval (fun i => (F (point hv z)).val i) g = 0 → z.val = 0) →
    ∀ (w : ℝ → ℝ), ContinuousOn w (Set.Icc 0 1) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, phase (MvPolynomial.eval
        (fun i => (F (point hv (onBoundary hr t))).val i) g) = circle (w t)) →
    ∀ d : ℤ, w 1 - w 0 = (d : ℝ) → d % 2 = (orderAtZero g : ℤ) % 2 := by sorry

end OMA.S_mo_258767
