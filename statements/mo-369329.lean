import Mathlib

/-!
# The space of periodizable tempered distributions

Source: https://mathoverflow.net/questions/369329
Credit: @treybeathard-jpg

The question's final occurrence of `S(R)` is read as `S′(R)`. The preceding
paragraph and the author's comment discuss extensions to generalized functions.
We use complex-valued Schwartz tests. A periodic tempered distribution on the
line represents a distribution on the circle.

`Rapid` uses the Schwartz-convolutor characterization of rapidly decreasing
distributions: convolving with a Schwartz test gives a Schwartz function, and
this operation is continuous. Our sign convention in that convolution uses a
reflected test. This reflection preserves Schwartz space. The usual
periodization on this class sums integer translates against each test.

Here maximality means existence of the unordered sum of the integer translates
on every Schwartz test. This is the weak sum corresponding to the original
translation formula. The theorem shows that the pointwise summability criterion
already gives a continuous map from the tests to ℓ¹. The domain is equipped with
the topology of convergence of each such orbit in ℓ¹. The last clause addresses
the topology inherited from the ambient weak space of tempered distributions.
-/

namespace OMA.S_mo_369329

open scoped ENNReal

abbrev Test := SchwartzMap ℝ ℂ
abbrev Dist := TemperedDistribution ℝ ℂ
noncomputable abbrev Seq := lp (fun _ : ℤ => ℂ) 1

noncomputable def translate (a : ℝ) : Test →L[ℂ] Test :=
  SchwartzMap.compSubConstCLM ℂ a

def Admissible (T : Dist) : Prop :=
  ∀ φ : Test, Summable (fun n : ℤ => ‖T (translate n φ)‖)

def Rapid (T : Dist) : Prop :=
  ∃ L : Test →L[ℂ] Test, ∀ (φ : Test) (x : ℝ), L φ x = T (translate x φ)

end OMA.S_mo_369329

namespace OMA.S_mo_369329

open scoped ENNReal

/-- Distributions whose integer translates admit an unordered scalar sum on every test. -/
noncomputable def Domain : Submodule ℂ Dist where
  carrier := {T | Admissible T}
  zero_mem' := by simp [Admissible]
  add_mem' := by
    intro S T hS hT φ
    exact ((hS φ).add (hT φ)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  smul_mem' := by
    intro c T hT φ
    change Summable (fun n : ℤ => ‖c * T (translate n φ)‖)
    simpa only [norm_mul] using
      (hT φ).mul_left ‖c‖

/-- The orbit evaluated on one test, with its absolute-summability witness. -/
noncomputable def orbit (T : Domain) (φ : Test) : Seq :=
  ⟨fun n => (T : Dist) (translate n φ), memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using T.property φ)⟩

/-- Pointwise convergence of test evaluations, each in the norm of `ℓ¹(ℤ)`. -/
noncomputable abbrev orbitTopology : TopologicalSpace Domain :=
  TopologicalSpace.induced (fun (T : Domain) (φ : Test) => orbit T φ) inferInstance

/-- A periodic distribution on the line, corresponding to a distribution on the circle. -/
def Periodic (T : Dist) : Prop := ∀ (m : ℤ) (φ : Test), T (translate m φ) = T φ

end OMA.S_mo_369329

namespace OMA.S_mo_369329

/-- The largest domain for unordered summation of integer translates, together with its
continuity, strict inclusions, and the obstruction to inherited weak continuity. -/
def Claim : Prop :=
  (∀ T : Dist, Admissible T ↔ ∀ φ : Test, Summable (fun n : ℤ => T (translate n φ))) ∧
  (∀ T : Dist, Rapid T → Admissible T) ∧
  (∃ T : Dist, Admissible T ∧ ¬ Rapid T) ∧
  (∃ T : Dist, ¬ Admissible T) ∧
  (∀ T : Domain, ∃ L : Test →L[ℂ] Seq, ∀ φ : Test, L φ = orbit T φ) ∧
  (∃ P : Domain →ₗ[ℂ] Dist,
    @Continuous Domain Dist orbitTopology _ P ∧
    ∀ T : Domain, Periodic (P T) ∧ ∀ φ : Test,
      P T φ = ∑' n : ℤ, (T : Dist) (translate n φ)) ∧
  (¬ ∃ F : {T : Dist // Admissible T} → Dist, Continuous F ∧
    ∀ T : {T : Dist // Admissible T}, Rapid T.val → ∀ φ : Test,
      F T φ = ∑' n : ℤ, T.val (translate n φ))


theorem main : Claim := by
  sorry

end OMA.S_mo_369329
