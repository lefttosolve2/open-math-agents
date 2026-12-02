import OMAStatements.S_mo_354185

namespace MO354185Proof

open OMA.S_mo_354185

theorem solve : ∀ (U V : Type) (pair : U → V → ℝ) (zeroDual : V) (f : U → ℝ) (x₀ : U),
    (∀ x, pair x zeroDual = 0) → (∀ x, f x₀ ≤ f x) →
    (⨅ x : U, fenchelBiconjugate pair f x) = ((f x₀ : ℝ) : EReal) := by
  intro U V pair z f x₀ hz hmin
  have hconj : fenchelConjugate pair f z ≤ ((-f x₀ : ℝ) : EReal) := by
    unfold fenchelConjugate
    refine iSup_le fun y => ?_
    rw [hz]; exact EReal.coe_le_coe_iff.2 (by linarith [hmin y])
  apply le_antisymm
  · refine (iInf_le _ x₀).trans ?_
    unfold fenchelBiconjugate
    refine iSup_le fun w => ?_
    have hF : ((pair x₀ w - f x₀ : ℝ) : EReal) ≤ fenchelConjugate pair f w := by
      unfold fenchelConjugate
      exact le_iSup (fun x => ((pair x w - f x : ℝ) : EReal)) x₀
    calc ((pair x₀ w : ℝ) : EReal) - fenchelConjugate pair f w
        ≤ ((pair x₀ w : ℝ) : EReal) - ((pair x₀ w - f x₀ : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl hF
      _ = ((f x₀ : ℝ) : EReal) := by rw [← EReal.coe_sub]; congr 1; ring
  · refine le_iInf fun x => ?_
    unfold fenchelBiconjugate
    refine le_trans ?_ (le_iSup _ z)
    calc ((f x₀ : ℝ) : EReal) = ((pair x z : ℝ) : EReal) - ((-f x₀ : ℝ) : EReal) := by
          rw [← EReal.coe_sub, hz]; congr 1; ring
      _ ≤ ((pair x z : ℝ) : EReal) - fenchelConjugate pair f z := EReal.sub_le_sub le_rfl hconj

end MO354185Proof

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := MO354185Proof.solve
