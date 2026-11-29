import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Centered
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.ScalarTest
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Homogeneity
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Reduction

namespace InfoTheory.Solutions.HypercontractivityRibbonDiscrete

open InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.HypercontractivityRibbonDiscreteSupport

private theorem ribbon_of_oneCoordinate_on_convex_side {m : ℕ} [Nonempty (Fin m)]
    (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (i : Fin m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2)
    (htest : OneCoordinateTest (show 2 ≤ m by omega) h0 h1 i p q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q := by
  let h2 : 2 ≤ m := by omega
  apply (ribbon_iff_norm h2 h0 h1 p q hp hpq).mpr
  apply contraction_of_centered h2 h0 h1 hp hpq
  apply centered_contraction_of_singleton hm h0 h1 hp hpq hdir
  intro j t hl hu
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  apply (singleton_contraction_iff h2 h0 h1 j hp0 hq0 hl hu).mpr
  apply (singleton_contraction_iff h2 h0 h1 i hp0 hq0 hl hu).mp
  apply htest _ (singletonInput_nonneg h2 i hl hu)
  intro j hj k hk
  simp [singletonInput, hj, hk]

/-- For any single fixed symbol, the full KL ribbon equals the norm test on
nonnegative inputs constant away from that symbol. -/
theorem ribbon_iff_oneCoordinate {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : Fin m)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      OneCoordinateTest (show 2 ≤ m by omega) h0 h1 i p q := by
  let h2 : 2 ≤ m := by omega
  constructor
  · intro h f hf _
    exact (ribbon_iff_norm h2 h0 h1 p q hp hpq).mp h f hf
  · intro htest
    by_cases hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2
    · exact ribbon_of_oneCoordinate_on_convex_side hm h0 h1 i hp hpq hdir htest
    · have hp2 : 2 ≤ p := (lt_of_not_ge fun h => hdir (Or.inr h)).le
      apply (ribbon_dual_iff h2 h0 h1 hp hpq).mpr
      exact ribbon_of_oneCoordinate_on_convex_side hm h0 h1 i
        (dualExponent_gt_one (hp.trans_le hpq)) (dualExponent_antitone hp hpq)
        (Or.inr (dualExponent_le_two (hp2.trans hpq)))
        ((oneCoordinateTest_dual_iff h2 h0 h1 i hp hpq).mp htest)

/-- A single real parameter on the closed interval from -1 to m-1 characterizes
the full catalogue ribbon, including channels with a negative eigenvalue. -/
theorem ribbon_iff_scalar {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      ∀ t : ℝ, -1 ≤ t → t ≤ (m : ℝ) - 1 →
        oneOutlierMoment ((m : ℝ) - 1) q (eigenvalue m α) t ≤
          (oneOutlierMoment ((m : ℝ) - 1) p 1 t) ^ (q / p) := by
  let i : Fin m := ⟨0, by omega⟩
  exact (ribbon_iff_oneCoordinate hm h0 h1 i hp hpq).trans
    (oneCoordinateTest_iff_scalar (by omega) h0 h1 i hp hpq)

end InfoTheory.Solutions.HypercontractivityRibbonDiscrete
